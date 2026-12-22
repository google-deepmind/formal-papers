module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Quasi-Fejér Recurrences, Metric Fejér Monotonicity, and Opial's Principle

Convergence of relaxed and perturbed iterative methods in metric and Hilbert spaces rests on two
complementary principles: deterministic Robbins–Siegmund quasi-Fejér scalar recurrences
`u (n + 1) ≤ (1 + α n) * u n - b n + ε n` with summable nonnegative perturbations, and anchor-wise
contraction of distances toward a set `C` of target points (`Metric.IsFejerMonotone`).

This module establishes the quantitative exponential Grönwall estimate, uniform boundedness,
dissipation summability, and limit existence for deterministic Robbins–Siegmund and additive
quasi-Fejér recurrences; develops `Metric.IsFejerMonotone` on pseudometric and complete metric
spaces together with boundedness, anchor-distance convergence, infimal-distance monotonicity, and
the vanishing-`Metric.infDist` criterion for strong convergence; and proves Opial's three-point
inner-product identity, strict `liminf` separation of weak limits, uniqueness of weak cluster
points in `C`, and Opial's weak convergence theorem in complete real inner product spaces via
Milman–Pettis reflexivity and Šmulian's sequential compactness theorem.

## Main declarations

- `robbins_siegmund_le_exp`: quantitative discrete Grönwall upper bound
  `u n ≤ (u 0 + ∑ k ∈ Finset.range n, ε k) * Real.exp (∑ i ∈ Finset.range n, α i)` for the
  perturbed descent recurrence `u (n + 1) ≤ (1 + α n) * u n - b n + ε n`.
- `robbins_siegmund_bddAbove`, `robbins_siegmund_summable`, `robbins_siegmund_tendsto_zero`,
  `robbins_siegmund_exists_tendsto`, `robbins_siegmund_deterministic`: boundedness of `u`,
  summability and vanishing of `b`, and convergence of `u` to a nonnegative limit under
  `Summable α` and `Summable ε`.
- `quasi_fejer_additive`: additive quasi-Fejér specialization (`α = 0`) yielding `Summable b`,
  `Tendsto b atTop (𝓝 0)`, and convergence of `u` to a nonnegative limit.
- `Metric.IsFejerMonotone`: predicate stating that `dist (x (n + 1)) z ≤ dist (x n) z` for every
  `z ∈ C` and `n : ℕ`, with `Metric.isFejerMonotone_def` and `Metric.isFejerMonotone_iff`.
- `Metric.isFejerMonotone_iff_antitone`, `Metric.IsFejerMonotone.dist_le_of_le`,
  `Metric.IsFejerMonotone.mono`, `Metric.IsFejerMonotone.shift`,
  `Metric.isFejerMonotone_const`, `Metric.isFejerMonotone_empty`: antitonicity equivalence and
  elementary closure properties of Fejér monotone sequences.
- `Metric.IsFejerMonotone.isBounded_range`, `Metric.IsFejerMonotone.existsUnique_tendsto_dist`,
  `Metric.IsFejerMonotone.exists_tendsto_dist`, `Metric.IsFejerMonotone.antitone_infDist`,
  `Metric.IsFejerMonotone.tendsto_infDist`,
  `Metric.IsFejerMonotone.tendsto_infDist_and_nonneg`,
  `Metric.IsFejerMonotone.exists_tendsto_infDist`: metric boundedness, anchor-distance
  convergence, and antitonicity and convergence of `Metric.infDist (x n) C` to
  `⨅ n, Metric.infDist (x n) C ≥ 0`.
- `Metric.IsFejerMonotone.exists_mem_and_tendsto_iff_tendsto_infDist_zero`: strong convergence of
  a Fejér monotone sequence in a complete metric space to a point of a nonempty closed set `C` is
  equivalent to `Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 0)`.
- `norm_sub_sq_eq_norm_sub_sq_add_two_inner_add`,
  `eventually_norm_sub_lt_of_tendsto_toWeakSpace`,
  `liminf_norm_sub_lt_of_tendsto_toWeakSpace`,
  `Metric.IsFejerMonotone.eq_of_tendsto_subseq_toWeakSpace`: Opial's three-point squared-norm
  identity, eventual and `liminf` strict dominance of weak limits over distinct anchors, and
  uniqueness of weak subsequential limits in `C`.
- `Metric.IsFejerMonotone.existsUnique_mem_and_tendsto_toWeakSpace`: Opial's weak convergence
  theorem for Fejér monotone sequences in complete real inner product spaces.
- `Metric.isFejerMonotone_singleton_zero_inv_two_pow_smul`,
  `Metric.not_isFejerMonotone_singleton_zero_two_pow_smul`,
  `Metric.exists_isFejerMonotone_and_not_isFejerMonotone`: nontrivial positive and negative
  separation witnesses `x⁺ n = (2⁻¹ : ℝ) ^ n • v` and `x⁻ n = (2 : ℝ) ^ n • v` for `C = {0}` on
  any nontrivial real normed space.

## References

* Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed
  Parameters*, arXiv:2110.07015 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Real Set Topology
open scoped InnerProductSpace

section RobbinsSiegmund

/-- Quantitative exponential Grönwall bound for deterministic Robbins–Siegmund recurrences:
if `0 ≤ u 0`, `α`, `b`, `ε` are pointwise nonnegative, and
`u (n + 1) ≤ (1 + α n) * u n - b n + ε n` for all `n : ℕ`, then
`u n ≤ (u 0 + ∑ k ∈ Finset.range n, ε k) * Real.exp (∑ i ∈ Finset.range n, α i)`. -/
theorem robbins_siegmund_le_exp {u α b ε : ℕ → ℝ}
    (hu0 : 0 ≤ u 0) (hα : ∀ n, 0 ≤ α n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ (1 + α n) * u n - b n + ε n) (n : ℕ) :
    u n ≤ (u 0 + ∑ k ∈ range n, ε k) * exp (∑ i ∈ range n, α i) := by
  have hrec' : ∀ m ≥ 0, u (m + 1) ≤ (1 + α m) * u m + ε m := fun m _ ↦ by
    linarith [hrec m, hb m]
  simpa only [Nat.Ico_zero_eq_range] using
    discrete_gronwall hu0 hrec' (fun m _ ↦ hα m) (fun m _ ↦ hε m) (Nat.zero_le n)

/-- Uniform upper boundedness of a sequence `u : ℕ → ℝ` satisfying a deterministic
Robbins–Siegmund recurrence with `0 ≤ u 0`, nonnegative `α, b, ε`, and summable `α, ε`. -/
theorem robbins_siegmund_bddAbove {u α b ε : ℕ → ℝ}
    (hu0 : 0 ≤ u 0) (hα : ∀ n, 0 ≤ α n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ (1 + α n) * u n - b n + ε n)
    (hα_sum : Summable α) (hε_sum : Summable ε) :
    BddAbove (range u) := by
  refine ⟨(u 0 + ∑' k, ε k) * exp (∑' i, α i), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hε_le : u 0 + ∑ k ∈ range n, ε k ≤ u 0 + ∑' k, ε k :=
    add_le_add_right (hε_sum.sum_le_tsum (range n) fun k _ ↦ hε k) (u 0)
  have hα_le : exp (∑ i ∈ range n, α i) ≤ exp (∑' i, α i) :=
    exp_le_exp.mpr (hα_sum.sum_le_tsum (range n) fun i _ ↦ hα i)
  have h0 : 0 ≤ u 0 + ∑' k, ε k := add_nonneg hu0 (tsum_nonneg hε)
  exact (robbins_siegmund_le_exp hu0 hα hb hε hrec n).trans
    (mul_le_mul hε_le hα_le (exp_nonneg _) h0)

private lemma robbins_siegmund_summable_eta {u α b ε : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hα : ∀ n, 0 ≤ α n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ (1 + α n) * u n - b n + ε n)
    (hα_sum : Summable α) (hε_sum : Summable ε) :
    Summable (fun n ↦ α n * u n + ε n) := by
  obtain ⟨M, hM⟩ := robbins_siegmund_bddAbove (hu 0) hα hb hε hrec hα_sum hε_sum
  have hαu : Summable (fun n ↦ α n * u n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hα n) (hu n))
      (fun n ↦ mul_le_mul_of_nonneg_left (hM (mem_range_self n)) (hα n))
      (hα_sum.mul_right M)
  exact hαu.add hε_sum

/-- Summability of the nonnegative dissipation sequence `b` in a deterministic Robbins–Siegmund
recurrence `u (n + 1) ≤ (1 + α n) * u n - b n + ε n` with nonnegative `u, α, b, ε` and summable
`α, ε`. -/
theorem robbins_siegmund_summable {u α b ε : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hα : ∀ n, 0 ≤ α n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ (1 + α n) * u n - b n + ε n)
    (hα_sum : Summable α) (hε_sum : Summable ε) :
    Summable b := by
  set η : ℕ → ℝ := fun n ↦ α n * u n + ε n
  have hη_nonneg : ∀ n, 0 ≤ η n := fun n ↦ add_nonneg (mul_nonneg (hα n) (hu n)) (hε n)
  have hη_sum : Summable η := robbins_siegmund_summable_eta hu hα hb hε hrec hα_sum hε_sum
  refine summable_of_sum_range_le hb (c := u 0 + ∑' n, η n) fun N ↦ ?_
  have htel : ∑ n ∈ range N, (u n - u (n + 1)) = u 0 - u N := sum_range_sub' u N
  have hstep : ∀ n ∈ range N, b n ≤ (u n - u (n + 1)) + η n := fun n _ ↦ by
    have := hrec n
    dsimp [η]
    linarith
  calc ∑ n ∈ range N, b n
      ≤ ∑ n ∈ range N, ((u n - u (n + 1)) + η n) := sum_le_sum hstep
    _ = ∑ n ∈ range N, (u n - u (n + 1)) + ∑ n ∈ range N, η n := sum_add_distrib
    _ = u 0 - u N + ∑ n ∈ range N, η n := by rw [htel]
    _ ≤ u 0 + ∑' n, η n := by
      linarith [hu N, hη_sum.sum_le_tsum (range N) fun n _ ↦ hη_nonneg n]

/-- Asymptotic vanishing `Tendsto b atTop (𝓝 0)` of the dissipation sequence `b` in a
deterministic Robbins–Siegmund recurrence with nonnegative `u, α, b, ε` and summable `α, ε`. -/
theorem robbins_siegmund_tendsto_zero {u α b ε : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hα : ∀ n, 0 ≤ α n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ (1 + α n) * u n - b n + ε n)
    (hα_sum : Summable α) (hε_sum : Summable ε) :
    Tendsto b atTop (𝓝 0) :=
  (robbins_siegmund_summable hu hα hb hε hrec hα_sum hε_sum).tendsto_atTop_zero

/-- Convergence of `u` to a finite nonnegative limit in a deterministic Robbins–Siegmund
recurrence `u (n + 1) ≤ (1 + α n) * u n - b n + ε n` with nonnegative `u, α, b, ε` and summable
`α, ε`. -/
theorem robbins_siegmund_exists_tendsto {u α b ε : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hα : ∀ n, 0 ≤ α n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ (1 + α n) * u n - b n + ε n)
    (hα_sum : Summable α) (hε_sum : Summable ε) :
    ∃ l ≥ 0, Tendsto u atTop (𝓝 l) := by
  set η : ℕ → ℝ := fun n ↦ α n * u n + ε n
  have hη_nonneg : ∀ n, 0 ≤ η n := fun n ↦ add_nonneg (mul_nonneg (hα n) (hu n)) (hε n)
  have hη_sum : Summable η := robbins_siegmund_summable_eta hu hα hb hε hrec hα_sum hε_sum
  set w : ℕ → ℝ := fun n ↦ u n - ∑ k ∈ range n, η k
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n ↦ by
    dsimp [w, η]
    rw [sum_range_succ]
    linarith [hrec n, hb n]
  have hw_bdd : BddBelow (range w) := by
    refine ⟨-(∑' k, η k), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [w]
    linarith [hu n, hη_sum.sum_le_tsum (range n) fun k _ ↦ hη_nonneg k]
  have hw_lim : Tendsto w atTop (𝓝 (⨅ n, w n)) := tendsto_atTop_ciInf hw_anti hw_bdd
  have hη_lim : Tendsto (fun n ↦ ∑ k ∈ range n, η k) atTop (𝓝 (∑' k, η k)) :=
    hη_sum.hasSum.tendsto_sum_nat
  have hu_lim : Tendsto u atTop (𝓝 ((⨅ n, w n) + ∑' k, η k)) := by
    have heq : u = fun n ↦ w n + ∑ k ∈ range n, η k :=
      funext fun n ↦ by simp only [w, sub_add_cancel]
    rw [heq]
    exact hw_lim.add hη_lim
  exact ⟨(⨅ n, w n) + ∑' k, η k, ge_of_tendsto' hu_lim hu, hu_lim⟩

/-- Deterministic Robbins–Siegmund theorem: for nonnegative sequences `u, α, b, ε : ℕ → ℝ`
satisfying `u (n + 1) ≤ (1 + α n) * u n - b n + ε n` with `Summable α` and `Summable ε`, `u` is
bounded above, `b` is summable and converges to `0`, and `u` converges to a nonnegative limit. -/
theorem robbins_siegmund_deterministic {u α b ε : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hα : ∀ n, 0 ≤ α n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ (1 + α n) * u n - b n + ε n)
    (hα_sum : Summable α) (hε_sum : Summable ε) :
    BddAbove (range u) ∧ Summable b ∧ Tendsto b atTop (𝓝 0) ∧ ∃ l ≥ 0, Tendsto u atTop (𝓝 l) :=
  ⟨robbins_siegmund_bddAbove (hu 0) hα hb hε hrec hα_sum hε_sum,
    robbins_siegmund_summable hu hα hb hε hrec hα_sum hε_sum,
    robbins_siegmund_tendsto_zero hu hα hb hε hrec hα_sum hε_sum,
    robbins_siegmund_exists_tendsto hu hα hb hε hrec hα_sum hε_sum⟩

/-- Additive quasi-Fejér recurrence theorem (`α = 0` specialization of Robbins–Siegmund): for
nonnegative sequences `u, b, ε : ℕ → ℝ` satisfying `u (n + 1) ≤ u n - b n + ε n` with
`Summable ε`, `b` is summable, `b n → 0`, and `u` converges to a nonnegative limit. -/
theorem quasi_fejer_additive {u b ε : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n)
    (hrec : ∀ n, u (n + 1) ≤ u n - b n + ε n) (hε_sum : Summable ε) :
    Summable b ∧ Tendsto b atTop (𝓝 0) ∧ ∃ l ≥ 0, Tendsto u atTop (𝓝 l) := by
  have hrec0 : ∀ n, u (n + 1) ≤ (1 + (0 : ℕ → ℝ) n) * u n - b n + ε n := fun n ↦ by
    simpa only [Pi.zero_apply, add_zero, one_mul] using hrec n
  exact (robbins_siegmund_deterministic hu (fun _ ↦ le_rfl) hb hε hrec0 summable_zero hε_sum).2

end RobbinsSiegmund

namespace Metric

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `x : ℕ → X` in a pseudometric space is Fejér monotone with respect to a target set
`C : Set X` if `dist (x (n + 1)) z ≤ dist (x n) z` for every `z ∈ C` and `n : ℕ`. -/
def IsFejerMonotone (C : Set X) (x : ℕ → X) : Prop :=
  ∀ z ∈ C, ∀ n : ℕ, dist (x (n + 1)) z ≤ dist (x n) z

/-- Definitional equality unfolding `Metric.IsFejerMonotone`. -/
lemma isFejerMonotone_def (C : Set X) (x : ℕ → X) :
    IsFejerMonotone C x = ∀ z ∈ C, ∀ n : ℕ, dist (x (n + 1)) z ≤ dist (x n) z :=
  rfl

/-- Pointwise characterization of `Metric.IsFejerMonotone`. -/
@[simp, grind =]
lemma isFejerMonotone_iff {C : Set X} {x : ℕ → X} :
    IsFejerMonotone C x ↔ ∀ z ∈ C, ∀ n : ℕ, dist (x (n + 1)) z ≤ dist (x n) z :=
  Iff.rfl

/-- A sequence `x : ℕ → X` is Fejér monotone with respect to `C` if and only if for every anchor
`z ∈ C`, the real distance sequence `fun n ↦ dist (x n) z` is antitone. -/
lemma isFejerMonotone_iff_antitone {C : Set X} {x : ℕ → X} :
    IsFejerMonotone C x ↔ ∀ z ∈ C, Antitone (fun n ↦ dist (x n) z) :=
  ⟨fun hx z hz ↦ antitone_nat_of_succ_le (hx z hz), fun h z hz n ↦ h z hz (Nat.le_succ n)⟩

/-- Multi-step anchor distance non-expansion: if `x` is Fejér monotone with respect to `C`, then
`dist (x n) z ≤ dist (x m) z` whenever `z ∈ C` and `m ≤ n`. -/
lemma IsFejerMonotone.dist_le_of_le {C : Set X} {x : ℕ → X} (hx : IsFejerMonotone C x)
    {z : X} (hz : z ∈ C) {m n : ℕ} (hmn : m ≤ n) :
    dist (x n) z ≤ dist (x m) z :=
  (isFejerMonotone_iff_antitone.mp hx z hz) hmn

/-- Subset antitonicity of `Metric.IsFejerMonotone` in the target set: if `C' ⊆ C` and `x` is
Fejér monotone with respect to `C`, then `x` is Fejér monotone with respect to `C'`. -/
lemma IsFejerMonotone.mono {C C' : Set X} {x : ℕ → X} (hsub : C' ⊆ C)
    (hx : IsFejerMonotone C x) : IsFejerMonotone C' x :=
  fun z hz n ↦ hx z (hsub hz) n

/-- Index-shift invariance of `Metric.IsFejerMonotone`: every tail `fun n ↦ x (n + k)` of a Fejér
monotone sequence with respect to `C` remains Fejér monotone with respect to `C`. -/
lemma IsFejerMonotone.shift {C : Set X} {x : ℕ → X} (hx : IsFejerMonotone C x) (k : ℕ) :
    IsFejerMonotone C (fun n ↦ x (n + k)) :=
  fun z hz n ↦ by simpa only [Nat.add_right_comm n 1 k] using hx z hz (n + k)

/-- Any constant sequence is Fejér monotone with respect to any subset `C`. -/
lemma isFejerMonotone_const (C : Set X) (a : X) :
    IsFejerMonotone C (fun _ ↦ a) :=
  fun _ _ _ ↦ le_rfl

/-- Every sequence is Fejér monotone with respect to the empty target set. -/
lemma isFejerMonotone_empty (x : ℕ → X) :
    IsFejerMonotone (∅ : Set X) x := by
  simp only [isFejerMonotone_iff, mem_empty_iff_false, IsEmpty.forall_iff, implies_true]

/-- If `x : ℕ → X` is Fejér monotone with respect to a nonempty set `C`, then `Set.range x` is
metrically bounded. -/
theorem IsFejerMonotone.isBounded_range {C : Set X} {x : ℕ → X}
    (hx : IsFejerMonotone C x) (hC : C.Nonempty) :
    Bornology.IsBounded (range x) := by
  obtain ⟨z₀, hz₀⟩ := hC
  rw [isBounded_iff]
  refine ⟨2 * dist (x 0) z₀, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  have hm : dist (x m) z₀ ≤ dist (x 0) z₀ := hx.dist_le_of_le hz₀ (Nat.zero_le m)
  have hn : dist (x n) z₀ ≤ dist (x 0) z₀ := hx.dist_le_of_le hz₀ (Nat.zero_le n)
  calc dist (x m) (x n)
      ≤ dist (x m) z₀ + dist z₀ (x n) := dist_triangle (x m) z₀ (x n)
    _ = dist (x m) z₀ + dist (x n) z₀ := by rw [dist_comm z₀ (x n)]
    _ ≤ 2 * dist (x 0) z₀ := by linarith

/-- For every anchor `z ∈ C`, the distance sequence `fun n ↦ dist (x n) z` of a Fejér monotone
sequence `x` converges to a unique nonnegative real limit. -/
theorem IsFejerMonotone.existsUnique_tendsto_dist {C : Set X} {x : ℕ → X}
    (hx : IsFejerMonotone C x) {z : X} (hz : z ∈ C) :
    ∃! l : ℝ, 0 ≤ l ∧ Tendsto (fun n ↦ dist (x n) z) atTop (𝓝 l) := by
  have hanti : Antitone (fun n ↦ dist (x n) z) := isFejerMonotone_iff_antitone.mp hx z hz
  have hbdd : BddBelow (range fun n ↦ dist (x n) z) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have hlim : Tendsto (fun n ↦ dist (x n) z) atTop (𝓝 (⨅ n, dist (x n) z)) :=
    tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ n, dist (x n) z, ⟨ge_of_tendsto' hlim fun _ ↦ dist_nonneg, hlim⟩, ?_⟩
  rintro l' ⟨-, hl'⟩
  exact tendsto_nhds_unique hl' hlim

/-- Existential form of anchor-distance convergence for a Fejér monotone sequence `x` and
`z ∈ C`. -/
theorem IsFejerMonotone.exists_tendsto_dist {C : Set X} {x : ℕ → X}
    (hx : IsFejerMonotone C x) {z : X} (hz : z ∈ C) :
    ∃ l ≥ 0, Tendsto (fun n ↦ dist (x n) z) atTop (𝓝 l) := by
  obtain ⟨l, ⟨hl0, hlim⟩, -⟩ := hx.existsUnique_tendsto_dist hz
  exact ⟨l, hl0, hlim⟩

/-- If `x` is Fejér monotone with respect to a nonempty set `C`, then the infimal distance sequence
`fun n ↦ Metric.infDist (x n) C` is antitone. -/
theorem IsFejerMonotone.antitone_infDist {C : Set X} {x : ℕ → X}
    (hx : IsFejerMonotone C x) (hC : C.Nonempty) :
    Antitone (fun n ↦ infDist (x n) C) := by
  intro m n hmn
  refine (le_infDist hC).mpr fun z hz ↦ ?_
  exact (infDist_le_dist_of_mem hz).trans (hx.dist_le_of_le hz hmn)

/-- If `x` is Fejér monotone with respect to a nonempty set `C`, then the infimal distance
sequence `fun n ↦ Metric.infDist (x n) C` converges to `⨅ n, Metric.infDist (x n) C`. -/
theorem IsFejerMonotone.tendsto_infDist {C : Set X} {x : ℕ → X}
    (hx : IsFejerMonotone C x) (hC : C.Nonempty) :
    Tendsto (fun n ↦ infDist (x n) C) atTop (𝓝 (⨅ n, infDist (x n) C)) :=
  tendsto_atTop_ciInf (hx.antitone_infDist hC)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact infDist_nonneg⟩

/-- If `x` is Fejér monotone with respect to a nonempty set `C`, then the infimal distance
sequence `fun n ↦ Metric.infDist (x n) C` converges to `⨅ n, Metric.infDist (x n) C` and this
infimum is nonnegative. -/
theorem IsFejerMonotone.tendsto_infDist_and_nonneg {C : Set X} {x : ℕ → X}
    (hx : IsFejerMonotone C x) (hC : C.Nonempty) :
    Tendsto (fun n ↦ infDist (x n) C) atTop (𝓝 (⨅ n, infDist (x n) C)) ∧
      0 ≤ ⨅ n, infDist (x n) C :=
  ⟨hx.tendsto_infDist hC, le_ciInf fun _ ↦ infDist_nonneg⟩

/-- If `x` is Fejér monotone with respect to a nonempty set `C`, then the infimal distance sequence
`fun n ↦ Metric.infDist (x n) C` converges to a nonnegative real limit. -/
theorem IsFejerMonotone.exists_tendsto_infDist {C : Set X} {x : ℕ → X}
    (hx : IsFejerMonotone C x) (hC : C.Nonempty) :
    ∃ l ≥ 0, Tendsto (fun n ↦ infDist (x n) C) atTop (𝓝 l) :=
  ⟨⨅ n, infDist (x n) C, le_ciInf fun _ ↦ infDist_nonneg, hx.tendsto_infDist hC⟩

end PseudoMetricSpace

section CompleteMetricSpace

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Strong convergence criterion for Fejér monotone sequences: in a complete metric space, a
sequence `x` that is Fejér monotone with respect to a nonempty closed set `C` converges strongly to
some point `x_star ∈ C` if and only if `Metric.infDist (x n) C → 0`. -/
theorem IsFejerMonotone.exists_mem_and_tendsto_iff_tendsto_infDist_zero
    {C : Set X} {x : ℕ → X} (hC : C.Nonempty) (hC_closed : IsClosed C)
    (hx : IsFejerMonotone C x) :
    (∃ x_star ∈ C, Tendsto x atTop (𝓝 x_star)) ↔
      Tendsto (fun n ↦ infDist (x n) C) atTop (𝓝 0) := by
  constructor
  · rintro ⟨x_star, hx_mem, hx_lim⟩
    have hdist_lim : Tendsto (fun n ↦ dist (x n) x_star) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx_lim
    exact squeeze_zero (fun _ ↦ infDist_nonneg) (fun _ ↦ infDist_le_dist_of_mem hx_mem) hdist_lim
  · intro hinf_lim
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hhalf : 0 < ε / 2 := half_pos hε
      have hev : ∀ᶠ n in atTop, infDist (x n) C < ε / 2 :=
        (tendsto_order.mp hinf_lim).2 (ε / 2) hhalf
      obtain ⟨N, hN⟩ := hev.exists
      obtain ⟨z, hzC, hxz⟩ := (infDist_lt_iff hC).mp hN
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm_le : dist (x m) z ≤ dist (x N) z := hx.dist_le_of_le hzC hm
      have hn_le : dist (x n) z ≤ dist (x N) z := hx.dist_le_of_le hzC hn
      calc dist (x m) (x n)
          ≤ dist (x m) z + dist z (x n) := dist_triangle (x m) z (x n)
        _ = dist (x m) z + dist (x n) z := by rw [dist_comm z (x n)]
        _ < ε := by linarith
    obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hcont : Tendsto (fun n ↦ infDist (x n) C) atTop (𝓝 (infDist x_star C)) :=
      ((continuous_infDist_pt C).tendsto x_star).comp hx_lim
    have hzero : infDist x_star C = 0 := tendsto_nhds_unique hcont hinf_lim
    have hx_mem : x_star ∈ C := (hC_closed.mem_iff_infDist_zero hC).mpr hzero
    exact ⟨x_star, hx_mem, hx_lim⟩

end CompleteMetricSpace

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Geometric contraction `n ↦ (2⁻¹ : ℝ) ^ n • v` in any real normed space is Fejér monotone with
respect to `{0}`. -/
theorem isFejerMonotone_singleton_zero_inv_two_pow_smul (v : E) :
    IsFejerMonotone ({0} : Set E) (fun n ↦ (2⁻¹ : ℝ) ^ n • v) := by
  rw [isFejerMonotone_iff]
  rintro z (rfl : z = 0) n
  have h0 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  simp only [dist_zero_right, norm_smul, Real.norm_of_nonneg (pow_nonneg h0 _)]
  have hpow : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ n := by
    rw [pow_succ]
    nlinarith [pow_nonneg h0 n]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg v)

/-- Geometric expansion `n ↦ (2 : ℝ) ^ n • v` along a nonzero vector `v ≠ 0` is not Fejér monotone
with respect to `{0}`. -/
theorem not_isFejerMonotone_singleton_zero_two_pow_smul {v : E} (hv : v ≠ 0) :
    ¬ IsFejerMonotone ({0} : Set E) (fun n ↦ (2 : ℝ) ^ n • v) := by
  rw [isFejerMonotone_iff]
  intro h
  have h0 := h 0 (mem_singleton 0) 0
  simp only [zero_add, pow_one, pow_zero, one_smul, dist_zero_right, norm_smul,
    Real.norm_ofNat] at h0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  linarith

variable (E) in
/-- On any nontrivial real normed space `E`, there exist a nonempty closed subset `C ⊆ E` and two
sequences `x_pos, x_neg : ℕ → E` such that `x_pos` is Fejér monotone with respect to `C` with
`x_pos 0 ≠ x_pos 1`, while `x_neg` is not Fejér monotone with respect to `C`. -/
theorem exists_isFejerMonotone_and_not_isFejerMonotone [Nontrivial E] :
    ∃ (C : Set E) (x_pos x_neg : ℕ → E),
      C.Nonempty ∧ IsClosed C ∧
        IsFejerMonotone C x_pos ∧ x_pos 0 ≠ x_pos 1 ∧
        ¬ IsFejerMonotone C x_neg := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨{0}, fun n ↦ (2⁻¹ : ℝ) ^ n • v, fun n ↦ (2 : ℝ) ^ n • v,
    singleton_nonempty 0, isClosed_singleton,
    isFejerMonotone_singleton_zero_inv_two_pow_smul v, ?_,
    not_isFejerMonotone_singleton_zero_two_pow_smul hv⟩
  intro heq
  have hnorm : ‖(2⁻¹ : ℝ) ^ 0 • v‖ = ‖(2⁻¹ : ℝ) ^ 1 • v‖ := congrArg norm heq
  simp only [pow_zero, one_smul, pow_one, norm_smul] at hnorm
  have hinv : ‖(2⁻¹ : ℝ)‖ = 2⁻¹ := by norm_num
  rw [hinv] at hnorm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  linarith

end Witnesses

end Metric

section Opial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-point squared-norm identity in a real inner product space:
`‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - z⟫_ℝ + ‖y - z‖ ^ 2`. -/
theorem norm_sub_sq_eq_norm_sub_sq_add_two_inner_add (x y z : E) :
    ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [hsub, norm_add_sq_real]

private lemma eventually_norm_sub_sq_add_lt_of_tendsto_toWeakSpace
    {x : ℕ → E} {x_star y : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x_star)))
    (hy : y ≠ x_star) :
    ∀ᶠ n in atTop, ‖x n - x_star‖ ^ 2 + ‖x_star - y‖ ^ 2 / 2 < ‖x n - y‖ ^ 2 := by
  have hδ : 0 < ‖x_star - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hy.symm)
  have heval : Tendsto (fun n ↦ ⟪x_star - y, x n⟫_ℝ) atTop (𝓝 ⟪x_star - y, x_star⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) (innerSL ℝ (x_star - y))
  have hinner_zero : Tendsto (fun n ↦ ⟪x n - x_star, x_star - y⟫_ℝ) atTop (𝓝 0) := by
    have hsub := heval.sub_const ⟪x_star - y, x_star⟫_ℝ
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [← inner_sub_right, real_inner_comm]
  have hev : ∀ᶠ n in atTop, -(‖x_star - y‖ ^ 2 / 4) < ⟪x n - x_star, x_star - y⟫_ℝ :=
    (tendsto_order.mp hinner_zero).1 _ (by linarith)
  filter_upwards [hev] with n hn
  have hid := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add (x n) x_star y
  linarith

/-- Eventual strict anchor dominance of weak limits in a real inner product space: if `x`
converges weakly to `x_star` and `y ≠ x_star`, then eventually `‖x n - x_star‖ < ‖x n - y‖`. -/
theorem eventually_norm_sub_lt_of_tendsto_toWeakSpace
    {x : ℕ → E} {x_star y : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x_star)))
    (hy : y ≠ x_star) :
    ∀ᶠ n in atTop, ‖x n - x_star‖ < ‖x n - y‖ := by
  have hδ : 0 < ‖x_star - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hy.symm)
  filter_upwards [eventually_norm_sub_sq_add_lt_of_tendsto_toWeakSpace hx hy] with n hn
  have hsq : ‖x n - x_star‖ ^ 2 < ‖x n - y‖ ^ 2 := by linarith
  exact ((sq_lt_sq.mp hsq).trans_le' (le_abs_self _)).trans_eq (abs_of_nonneg (norm_nonneg _))

/-- Opial's strict `liminf` inequality: if `x : ℕ → E` converges weakly to `x_star` in a real
inner product space and `y ≠ x_star`, then
`liminf (fun n ↦ ‖x n - x_star‖) atTop < liminf (fun n ↦ ‖x n - y‖) atTop`. -/
theorem liminf_norm_sub_lt_of_tendsto_toWeakSpace
    {x : ℕ → E} {x_star y : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x_star)))
    (hy : y ≠ x_star) :
    liminf (fun n ↦ ‖x n - x_star‖) atTop < liminf (fun n ↦ ‖x n - y‖) atTop := by
  have hδ : 0 < ‖x_star - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hy.symm)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  set R : ℝ := max 1 (|C| + ‖x_star‖ + ‖y‖)
  have hR_pos : 0 < R := lt_max_of_lt_left zero_lt_one
  have hbound_xstar (n : ℕ) : ‖x n - x_star‖ ≤ R := by
    have hxn : ‖x n‖ ≤ C := hC (x n) (mem_range_self n)
    have hC_le : C ≤ |C| := le_abs_self C
    have htri : ‖x n - x_star‖ ≤ ‖x n‖ + ‖x_star‖ := norm_sub_le (x n) x_star
    have hle : ‖x n - x_star‖ ≤ |C| + ‖x_star‖ + ‖y‖ := by linarith [norm_nonneg y]
    exact hle.trans (le_max_right 1 _)
  have hbound_y (n : ℕ) : ‖x n - y‖ ≤ R := by
    have hxn : ‖x n‖ ≤ C := hC (x n) (mem_range_self n)
    have hC_le : C ≤ |C| := le_abs_self C
    have htri : ‖x n - y‖ ≤ ‖x n‖ + ‖y‖ := norm_sub_le (x n) y
    have hle : ‖x n - y‖ ≤ |C| + ‖x_star‖ + ‖y‖ := by linarith [norm_nonneg x_star]
    exact hle.trans (le_max_right 1 _)
  set η : ℝ := min R (‖x_star - y‖ ^ 2 / (6 * R))
  have hη_pos : 0 < η := lt_min hR_pos (div_pos hδ (by positivity))
  have hη_le_R : η ≤ R := min_le_left _ _
  have hη_le_div : η ≤ ‖x_star - y‖ ^ 2 / (6 * R) := min_le_right _ _
  have hη_quad : 2 * η * R + η ^ 2 ≤ ‖x_star - y‖ ^ 2 / 2 := by
    have h1 : 2 * η * R ≤ 2 * (‖x_star - y‖ ^ 2 / (6 * R)) * R := by gcongr
    have h2 : η ^ 2 ≤ η * R := by rw [sq]; gcongr
    have h3 : η * R ≤ (‖x_star - y‖ ^ 2 / (6 * R)) * R := by gcongr
    have hR_ne : R ≠ 0 := hR_pos.ne'
    have hsimp : (‖x_star - y‖ ^ 2 / (6 * R)) * R = ‖x_star - y‖ ^ 2 / 6 := by field_simp
    linarith
  have hev_eta : ∀ᶠ n in atTop, ‖x n - x_star‖ + η ≤ ‖x n - y‖ := by
    filter_upwards [eventually_norm_sub_sq_add_lt_of_tendsto_toWeakSpace hx hy] with n hn
    have hnx : ‖x n - x_star‖ ≤ R := hbound_xstar n
    have hsq_le : (‖x n - x_star‖ + η) ^ 2 < ‖x n - y‖ ^ 2 := by
      have hexp :
          (‖x n - x_star‖ + η) ^ 2 = ‖x n - x_star‖ ^ 2 + 2 * η * ‖x n - x_star‖ + η ^ 2 := by
        ring
      have hmid : 2 * η * ‖x n - x_star‖ ≤ 2 * η * R := by gcongr
      linarith
    nlinarith [norm_nonneg (x n - x_star), norm_nonneg (x n - y)]
  have hbdd_below_xstar : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n - x_star‖) :=
    isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg _⟩
  have hcobdd_xstar : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n - x_star‖) :=
    isCoboundedUnder_ge_of_le atTop hbound_xstar
  have hbdd_below_add : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n - x_star‖ + η) :=
    isBoundedUnder_of ⟨0, fun n ↦ by positivity⟩
  have hcobdd_y : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n - y‖) :=
    isCoboundedUnder_ge_of_le atTop hbound_y
  have hliminf_le :
      liminf (fun n ↦ ‖x n - x_star‖ + η) atTop ≤ liminf (fun n ↦ ‖x n - y‖) atTop :=
    liminf_le_liminf hev_eta hbdd_below_add hcobdd_y
  have hliminf_add :
      liminf (fun n ↦ ‖x n - x_star‖ + η) atTop = liminf (fun n ↦ ‖x n - x_star‖) atTop + η :=
    liminf_add_const atTop (fun n ↦ ‖x n - x_star‖) η hcobdd_xstar hbdd_below_xstar
  linarith

/-- Uniqueness of weak subsequential cluster points in `C` for a Fejér monotone sequence in a real
inner product space: if `x ∘ φ` converges weakly to `z₁ ∈ C` and `x ∘ ψ` converges weakly to
`z₂ ∈ C` along strictly increasing index maps `φ, ψ : ℕ → ℕ`, then `z₁ = z₂`. -/
theorem Metric.IsFejerMonotone.eq_of_tendsto_subseq_toWeakSpace
    {C : Set E} {x : ℕ → E} (hx : Metric.IsFejerMonotone C x)
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ E (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ E z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, -, hl₁⟩ := hx.exists_tendsto_dist hz₁
  obtain ⟨l₂, -, hl₂⟩ := hx.exists_tendsto_dist hz₂
  have hl₁_norm : Tendsto (fun n ↦ ‖x n - z₁‖) atTop (𝓝 l₁) := by
    simpa only [dist_eq_norm] using hl₁
  have hl₂_norm : Tendsto (fun n ↦ ‖x n - z₂‖) atTop (𝓝 l₂) := by
    simpa only [dist_eq_norm] using hl₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁_norm.pow 2).sub (hl₂_norm.pow 2)
  have hid (w : E) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hφ.tendsto_atTop
  have hψ_diff : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hψ.tendsto_atTop
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Opial's weak convergence theorem: in a complete real inner product space `E`, if `C ⊆ E` is
nonempty, `x : ℕ → E` is Fejér monotone with respect to `C`, and every weakly convergent
subsequence `x ∘ φ` (`StrictMono φ`) has its weak limit in `C`, then `x` converges weakly to a
unique point `x_star ∈ C`. -/
theorem Metric.IsFejerMonotone.existsUnique_mem_and_tendsto_toWeakSpace [CompleteSpace E]
    {C : Set E} {x : ℕ → E} (hC : C.Nonempty) (hx : Metric.IsFejerMonotone C x)
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : E,
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) → z ∈ C) :
    ∃! x_star : E, x_star ∈ C ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
  have hbdd : Bornology.IsBounded (range x) := hx.isBounded_range hC
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ E '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨x_star, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hx_star_mem : x_star ∈ C := hcluster φ₀ hφ₀ x_star hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ C := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = x_star :=
      hx.eq_of_tendsto_subseq_toWeakSpace hψ hφ₀ hz_mem hx_star_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨x_star, ⟨hx_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hfull)

end Opial
