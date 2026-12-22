/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Perturbed Krasnoselskii–Mann Iterations for Nonexpansive, Averaged, and Metric Operators

This module establishes weak Hilbert-space convergence and strong finite-dimensional convergence
for inexact and perturbed Krasnoselskii–Mann fixed-point iterations under summable additive
perturbations, proved under standard Lean axioms:

- `PaperLib.Optimization.inexactKM`: generalized Krasnoselskii–Mann iteration
  $x_{k+1} = (1 - \mu_k) x_k + \mu_k N(x_k) + e_k$ for a $1$-Lipschitz map $N$, variable weights
  $\mu_k \in [0, 1]$ with $\mu_k(1 - \mu_k) \ge c > 0$ eventually, and summable $\|e_k\|$.
- `PaperLib.Optimization.perturbedKM`: Combettes's perturbed Krasnoselskii–Mann iteration
  $x_{k+1} = x_k + \lambda_k (T(x_k) + \varepsilon_k - x_k)$ for firmly nonexpansive maps
  with $\lambda_k \in [\gamma, 2 - \gamma]$ ($\gamma \in (0, 1)$) and for $\alpha$-averaged maps
  with $\lambda_k \in [\gamma, \alpha^{-1} - \gamma]$ (in particular $\lambda_k \equiv 1$).
- Weighted metric-operator convergence
  (`PaperLib.Optimization.existsUnique_mem_and_tendsto_inexact_isMetricFirmlyNonexpansive`) for
  $x_{k+1} = T(x_k) + e_k$ when $T$ is $M$-firmly nonexpansive with respect to a positive
  definite metric operator $M$.
- Hypothesis sharpness demonstrating necessity of firm nonexpansiveness in Combettes's theorem
  (`PaperLib.Optimization.exists_nontrivial_perturbedKM_divergent_of_not_isFirmlyNonexpansive`).

## Main definitions

- `PaperLib.Optimization.inexactKM`: generalized inexact Krasnoselskii–Mann sequence
  $x_{k+1} = (1 - \mu_k) x_k + \mu_k N(x_k) + e_k$.
- `PaperLib.Optimization.perturbedKM`: perturbed Krasnoselskii–Mann sequence
  $x_{k+1} = x_k + \lambda_k (T(x_k) + \varepsilon_k - x_k)$.

## Main results

- `PaperLib.Optimization.inexactKM_def`, `PaperLib.Optimization.inexactKM_zero`,
  `PaperLib.Optimization.inexactKM_succ`, `PaperLib.Optimization.eq_inexactKM_of_succ`,
  `PaperLib.Optimization.inexactKM_zero_err`
- `PaperLib.Optimization.perturbedKM_def`, `PaperLib.Optimization.perturbedKM_zero`,
  `PaperLib.Optimization.perturbedKM_succ`, `PaperLib.Optimization.eq_perturbedKM_of_succ`
- `PaperLib.Optimization.existsUnique_mem_and_tendsto_toWeakSpace_inexactKM`,
  `PaperLib.Optimization.existsUnique_mem_and_tendsto_inexactKM`
- Firmly nonexpansive perturbed KM convergence:
`PaperLib.Optimization.existsUnique_mem_and_tendsto_toWeakSpace_perturbedKM_of_isFirmlyNonexpansive`
  and `PaperLib.Optimization.existsUnique_mem_and_tendsto_perturbedKM_of_isFirmlyNonexpansive`
- `PaperLib.Optimization.existsUnique_mem_and_tendsto_toWeakSpace_perturbedKM_of_isAveraged`,
  `PaperLib.Optimization.existsUnique_mem_and_tendsto_perturbedKM_of_isAveraged`,
  `PaperLib.Optimization.existsUnique_mem_and_tendsto_of_inexact_isAveraged`
- Weighted metric-operator convergence:
`PaperLib.Optimization.existsUnique_mem_and_tendsto_toWeakSpace_inexact_isMetricFirmlyNonexpansive`
  and `PaperLib.Optimization.existsUnique_mem_and_tendsto_inexact_isMetricFirmlyNonexpansive`
- `PaperLib.Optimization.exists_nontrivial_perturbedKM_divergent_of_not_isFirmlyNonexpansive`

## References

- W. R. Mann (1953), *Mean Value Methods in Iteration*, Proc. Amer. Math. Soc. 4, 506–510,
  `doi:10.1090/s0002-9939-1953-0054846-3`.
- F. E. Browder and W. V. Petryshyn (1967), *Construction of fixed points of nonlinear mappings in
  Hilbert space*, J. Math. Anal. Appl. 20, 197–228, `doi:10.1016/0022-247x(67)90085-6`.
- P. L. Combettes and J.-C. Pesquet (2011), *Proximal Splitting Methods in Signal Processing*, in
  *Fixed-Point Algorithms for Inverse Problems in Science and Engineering*, Springer,
  `doi:10.1007/978-1-4419-9569-8_10`.
- H. H. Bauschke and P. L. Combettes (2017), *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Springer, `doi:10.1007/978-3-319-48311-5`.
* Nicholas Di, Eric C. Chi, Samy Wu Fung, *A Monte Carlo Approach for Nonsmooth Convex
  Optimization via Proximal Splitting Algorithms*, arXiv:2509.07914 (2025) (source licensed
  under CC BY 4.0).

## Tags

Krasnoselskii-Mann iteration, proximal splitting, firmly nonexpansive, averaged operator,
metric operator, weak convergence, Fejér monotonicity
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Definitions of Inexact and Perturbed Krasnoselskii–Mann Iterations -/

section IterationDefs

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Generalized inexact Krasnoselskii–Mann sequence generated by `N : F → F`, weights
`μ : ℕ → ℝ`, additive errors `e : ℕ → F`, and initial point `x₀ : F`:
`x (k + 1) = (1 - μ k) • x k + μ k • N (x k) + e k`. -/
@[expose]
def inexactKM (N : F → F) (μ : ℕ → ℝ) (e : ℕ → F) (x₀ : F) : ℕ → F
  | 0 => x₀
  | k + 1 => (1 - μ k) • inexactKM N μ e x₀ k + μ k • N (inexactKM N μ e x₀ k) + e k

/-- Stepwise definitional equation for `PaperLib.Optimization.inexactKM`. -/
theorem inexactKM_def (N : F → F) (μ : ℕ → ℝ) (e : ℕ → F) (x₀ : F) :
    ∀ k : ℕ,
      inexactKM N μ e x₀ k =
        match k with
        | 0 => x₀
        | m + 1 =>
            (1 - μ m) • inexactKM N μ e x₀ m + μ m • N (inexactKM N μ e x₀ m) + e m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `PaperLib.Optimization.inexactKM` at step `0`. -/
@[simp, grind =]
theorem inexactKM_zero (N : F → F) (μ : ℕ → ℝ) (e : ℕ → F) (x₀ : F) :
    inexactKM N μ e x₀ 0 = x₀ :=
  rfl

/-- Successor recurrence of `PaperLib.Optimization.inexactKM`. -/
@[simp, grind =]
theorem inexactKM_succ (N : F → F) (μ : ℕ → ℝ) (e : ℕ → F) (x₀ : F) (k : ℕ) :
    inexactKM N μ e x₀ (k + 1) =
      (1 - μ k) • inexactKM N μ e x₀ k + μ k • N (inexactKM N μ e x₀ k) + e k :=
  rfl

/-- Any sequence satisfying `x (k + 1) = (1 - μ k) • x k + μ k • N (x k) + e k` coincides with
`inexactKM N μ e (x 0)`. -/
theorem eq_inexactKM_of_succ {N : F → F} {μ : ℕ → ℝ} {e x : ℕ → F}
    (hstep : ∀ k, x (k + 1) = (1 - μ k) • x k + μ k • N (x k) + e k) (k : ℕ) :
    x k = inexactKM N μ e (x 0) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hstep k, ih, inexactKM_succ]

/-- When `e = 0`, `inexactKM` coincides with `krasnoselskiiMann`. -/
theorem inexactKM_zero_err (N : F → F) (μ : ℕ → ℝ) (x₀ : F) :
    inexactKM N μ 0 x₀ = krasnoselskiiMann N μ x₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Perturbed Krasnoselskii–Mann sequence generated by `T : F → F`, relaxation parameters
`lam : ℕ → ℝ`, perturbations `eps : ℕ → F`, and initial point `x₀ : F`:
`x (k + 1) = x k + lam k • (T (x k) + eps k - x k)`. -/
@[expose]
def perturbedKM (T : F → F) (lam : ℕ → ℝ) (eps : ℕ → F) (x₀ : F) : ℕ → F
  | 0 => x₀
  | k + 1 =>
      perturbedKM T lam eps x₀ k +
        lam k • (T (perturbedKM T lam eps x₀ k) + eps k - perturbedKM T lam eps x₀ k)

/-- Stepwise definitional equation for `PaperLib.Optimization.perturbedKM`. -/
theorem perturbedKM_def (T : F → F) (lam : ℕ → ℝ) (eps : ℕ → F) (x₀ : F) :
    ∀ k : ℕ,
      perturbedKM T lam eps x₀ k =
        match k with
        | 0 => x₀
        | m + 1 =>
            perturbedKM T lam eps x₀ m +
              lam m • (T (perturbedKM T lam eps x₀ m) + eps m - perturbedKM T lam eps x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `PaperLib.Optimization.perturbedKM` at step `0`. -/
@[simp, grind =]
theorem perturbedKM_zero (T : F → F) (lam : ℕ → ℝ) (eps : ℕ → F) (x₀ : F) :
    perturbedKM T lam eps x₀ 0 = x₀ :=
  rfl

/-- Successor recurrence of `PaperLib.Optimization.perturbedKM`. -/
@[simp, grind =]
theorem perturbedKM_succ (T : F → F) (lam : ℕ → ℝ) (eps : ℕ → F) (x₀ : F) (k : ℕ) :
    perturbedKM T lam eps x₀ (k + 1) =
      perturbedKM T lam eps x₀ k +
        lam k • (T (perturbedKM T lam eps x₀ k) + eps k - perturbedKM T lam eps x₀ k) :=
  rfl

/-- Any sequence satisfying `x (k + 1) = x k + lam k • (T (x k) + eps k - x k)` coincides with
`perturbedKM T lam eps (x 0)`. -/
theorem eq_perturbedKM_of_succ {T : F → F} {lam : ℕ → ℝ} {eps x : ℕ → F}
    (hstep : ∀ k, x (k + 1) = x k + lam k • (T (x k) + eps k - x k)) (k : ℕ) :
    x k = perturbedKM T lam eps (x 0) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hstep k, ih, perturbedKM_succ]

end IterationDefs

/-! ### General $1$-Lipschitz Inexact Krasnoselskii–Mann Convergence -/

section GeneralInexactKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma summable_norm_sq_of_summable_norm {e : ℕ → H} (he : Summable (fun k ↦ ‖e k‖)) :
    Summable (fun k ↦ ‖e k‖ ^ 2) := by
  have he_lim : Tendsto (fun k ↦ ‖e k‖) atTop (𝓝 0) := he.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp he_lim).2 1 zero_lt_one)
  refine (summable_nat_add_iff N).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ((summable_nat_add_iff N).mpr he)
  have hle1 : ‖e (k + N)‖ ≤ 1 := (hN (k + N) (Nat.le_add_left N k)).le
  nlinarith [norm_nonneg (e (k + N))]

private lemma hilbert_surjective_inclusionInDoubleDual [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

private lemma weak_cluster_eq_unique {x : ℕ → H} {C : Set H}
    (hdist : ∀ p ∈ C, ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - p‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, -, hl₁⟩ := hdist z₁ hz₁
  obtain ⟨l₂, -, hl₂⟩ := hdist z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid : ∀ w : H, ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := fun w ↦ by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hi : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Weak Hilbert-space convergence of inexact Krasnoselskii–Mann iterations** for a
$1$-Lipschitz operator `N : H → H` with nonempty fixed-point set, relaxation parameters
`μ k ∈ [0, 1]` satisfying `c ≤ μ k * (1 - μ k)` eventually for some `c > 0`, and summable
additive errors `∑ ‖e k‖ < ∞`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_inexactKM [CompleteSpace H]
    {N : H → H} (hN : LipschitzWith 1 N) (hfix : (Function.fixedPoints N).Nonempty)
    {μ : ℕ → ℝ} (hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : ∀ k, μ k ≤ 1)
    (hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ μ k * (1 - μ k))
    {e x : ℕ → H} (hstep : ∀ k, x (k + 1) = (1 - μ k) • x k + μ k • N (x k) + e k)
    (he_sum : Summable (fun k ↦ ‖e k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints N ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hkm_le : ∀ p ∈ Function.fixedPoints N, ∀ k,
      ‖(1 - μ k) • x k + μ k • N (x k) - p‖ ≤ ‖x k - p‖ := fun p hp k ↦ by
    have hlin : (1 - μ k) • x k + μ k • N (x k) - p =
        (1 - μ k) • (x k - p) + μ k • (N (x k) - p) := by module
    have hNp : ‖N (x k) - p‖ ≤ ‖x k - p‖ := by
      simpa [Function.mem_fixedPoints_iff.mp hp, dist_eq_norm] using hN.dist_le_mul (x k) p
    calc ‖(1 - μ k) • x k + μ k • N (x k) - p‖
        ≤ ‖(1 - μ k) • (x k - p)‖ + ‖μ k • (N (x k) - p)‖ := by
          rw [hlin]; exact norm_add_le _ _
      _ = (1 - μ k) * ‖x k - p‖ + μ k * ‖N (x k) - p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hμ1 k)),
            Real.norm_of_nonneg (hμ0 k)]
      _ ≤ (1 - μ k) * ‖x k - p‖ + μ k * ‖x k - p‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hNp (hμ0 k))
      _ = ‖x k - p‖ := by ring
  have hnorm_step : ∀ p ∈ Function.fixedPoints N, ∀ k, ‖x (k + 1) - p‖ ≤ ‖x k - p‖ + ‖e k‖ :=
    fun p hp k ↦ by
      calc ‖x (k + 1) - p‖ = ‖((1 - μ k) • x k + μ k • N (x k) - p) + e k‖ := by
            rw [hstep k]; congr 1; abel
        _ ≤ ‖(1 - μ k) • x k + μ k • N (x k) - p‖ + ‖e k‖ := norm_add_le _ _
        _ ≤ ‖x k - p‖ + ‖e k‖ := add_le_add (hkm_le p hp k) le_rfl
  have hdist_lim : ∀ p ∈ Function.fixedPoints N,
      ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - p‖) atTop (𝓝 l) := fun p hp ↦
    (quasi_fejer_additive (u := fun k ↦ ‖x k - p‖) (b := fun _ ↦ 0) (ε := fun k ↦ ‖e k‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [sub_zero] using hnorm_step p hp k) he_sum).2.2
  obtain ⟨p₀, hp₀⟩ := hfix
  have hbdd_dist : ∃ M ≥ 0, ∀ k, ‖x k - p₀‖ ≤ M := by
    obtain ⟨M, hM⟩ := robbins_siegmund_bddAbove (u := fun k ↦ ‖x k - p₀‖) (α := fun _ ↦ 0)
      (b := fun _ ↦ 0) (ε := fun k ↦ ‖e k‖) (norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hnorm_step p₀ hp₀ k) summable_zero he_sum
    exact ⟨max 0 M, le_max_left _ _, fun k ↦ (hM (mem_range_self k)).trans (le_max_right _ _)⟩
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hbdd_dist
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M₀ + ‖p₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc ‖x k‖ = ‖(x k - p₀) + p₀‖ := by abel_nf
      _ ≤ ‖x k - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ M₀ + ‖p₀‖ := add_le_add (hM₀ k) le_rfl
  have he_sq_sum : Summable (fun k ↦ ‖e k‖ ^ 2) := summable_norm_sq_of_summable_norm he_sum
  have hres_sum : Summable (fun k ↦ μ k * (1 - μ k) * ‖x k - N (x k)‖ ^ 2) := by
    have hrec_sq : ∀ k, ‖x (k + 1) - p₀‖ ^ 2 ≤
        ‖x k - p₀‖ ^ 2 - μ k * (1 - μ k) * ‖x k - N (x k)‖ ^ 2 +
          (2 * M₀ * ‖e k‖ + ‖e k‖ ^ 2) := fun k ↦ by
      set y := (1 - μ k) • x k + μ k • N (x k)
      have hy_sub : y - p₀ = (1 - μ k) • (x k - p₀) + μ k • (N (x k) - p₀) := by
        dsimp only [y]; module
      have hNp₀ : ‖N (x k) - p₀‖ ^ 2 ≤ ‖x k - p₀‖ ^ 2 := by
        have hd : ‖N (x k) - p₀‖ ≤ ‖x k - p₀‖ := by
          simpa [Function.mem_fixedPoints_iff.mp hp₀, dist_eq_norm] using hN.dist_le_mul (x k) p₀
        exact pow_le_pow_left₀ (norm_nonneg _) hd 2
      have haff : ‖y - p₀‖ ^ 2 ≤
          ‖x k - p₀‖ ^ 2 - μ k * (1 - μ k) * ‖x k - N (x k)‖ ^ 2 := by
        rw [hy_sub, norm_one_sub_smul_add_smul_sq,
          show (x k - p₀) - (N (x k) - p₀) = x k - N (x k) by abel]
        have hmul : μ k * ‖N (x k) - p₀‖ ^ 2 ≤ μ k * ‖x k - p₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hNp₀ (hμ0 k)
        linarith
      have hy_bd : ‖y - p₀‖ ≤ M₀ := (hkm_le p₀ hp₀ k).trans (hM₀ k)
      have hexp : ‖x (k + 1) - p₀‖ ^ 2 ≤ ‖y - p₀‖ ^ 2 + 2 * ‖y - p₀‖ * ‖e k‖ + ‖e k‖ ^ 2 := by
        rw [hstep k, show y + e k - p₀ = (y - p₀) + e k by abel, norm_add_sq_real]
        linarith [real_inner_le_norm (y - p₀) (e k)]
      have hcross : 2 * ‖y - p₀‖ * ‖e k‖ ≤ 2 * M₀ * ‖e k‖ := by nlinarith [norm_nonneg (e k)]
      linarith
    exact (quasi_fejer_additive (u := fun k ↦ ‖x k - p₀‖ ^ 2)
      (b := fun k ↦ μ k * (1 - μ k) * ‖x k - N (x k)‖ ^ 2)
      (ε := fun k ↦ 2 * M₀ * ‖e k‖ + ‖e k‖ ^ 2)
      (fun _ ↦ sq_nonneg _)
      (fun k ↦ mul_nonneg (mul_nonneg (hμ0 k) (sub_nonneg.mpr (hμ1 k))) (sq_nonneg _))
      (fun _ ↦ by positivity) hrec_sq ((he_sum.mul_left (2 * M₀)).add he_sq_sum)).1
  obtain ⟨c, hc0, hcev⟩ := hc
  have hres_zero : Tendsto (fun k ↦ x k - N (x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hcsq : Tendsto (fun k ↦ c * ‖x k - N (x k)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg hc0.le (sq_nonneg _)) ?_
        hres_sum.tendsto_atTop_zero
      filter_upwards [hcev] with k hk
      exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    have hsq : Tendsto (fun k ↦ ‖x k - N (x k)‖ ^ 2) atTop (𝓝 0) := by
      simpa [hc0.ne'] using hcsq.const_mul c⁻¹
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ Function.fixedPoints N := fun φ hφ z hz ↦
    isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero hN hz
      ((tendsto_zero_iff_norm_tendsto_zero.mp hres_zero).comp hφ.tendsto_atTop)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hilbert_surjective_inclusionInDoubleDual hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ Function.fixedPoints N := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ Function.fixedPoints N := hcluster _ hψ z hlim_z
    have hz_eq : z = xStar := weak_cluster_eq_unique hdist_lim hψ hφ₀ hz_mem hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- **Finite-dimensional strong convergence of inexact Krasnoselskii–Mann iterations** for a
$1$-Lipschitz operator `N : H → H`. -/
theorem existsUnique_mem_and_tendsto_inexactKM [FiniteDimensional ℝ H]
    {N : H → H} (hN : LipschitzWith 1 N) (hfix : (Function.fixedPoints N).Nonempty)
    {μ : ℕ → ℝ} (hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : ∀ k, μ k ≤ 1)
    (hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ μ k * (1 - μ k))
    {e x : ℕ → H} (hstep : ∀ k, x (k + 1) = (1 - μ k) • x k + μ k • N (x k) + e k)
    (he_sum : Summable (fun k ↦ ‖e k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints N ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_inexactKM hN hfix hμ0 hμ1 hc hstep he_sum
  have hx_strong : Tendsto x atTop (𝓝 xStar) :=
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

end GeneralInexactKM

/-! ### Perturbed KM for Firmly Nonexpansive and $\alpha$-Averaged Operators -/

section PerturbedKMFirmAndAveraged

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fixedPoints_two_smul_sub_id {T : H → H} :
    Function.fixedPoints (fun x ↦ (2 : ℝ) • T x - x) = Function.fixedPoints T := by
  ext x
  simp only [Function.mem_fixedPoints_iff]
  constructor
  · intro h
    have h2 : (2 : ℝ) • T x = (2 : ℝ) • x := by
      rw [sub_eq_iff_eq_add.mp h, ← two_smul ℝ x]
    exact smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) h2
  · intro h
    rw [h, two_smul, add_sub_cancel_right]

/-- **Combettes's perturbed Krasnoselskii–Mann weak convergence theorem** in a real Hilbert space
for a firmly nonexpansive operator `T : H → H` (`IsFirmlyNonexpansive T`), relaxation weights
`lam k ∈ [γ, 2 - γ]` (`γ ∈ (0, 1)`), and summable perturbations `∑ ‖eps k‖ < ∞`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_perturbedKM_of_isFirmlyNonexpansive
    [CompleteSpace H] {T : H → H} (hT : IsFirmlyNonexpansive T)
    (hfix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {lam : ℕ → ℝ} (hlam : ∀ k, γ ≤ lam k ∧ lam k ≤ 2 - γ)
    {eps x : ℕ → H} (hstep : ∀ k, x (k + 1) = x k + lam k • (T (x k) + eps k - x k))
    (heps_sum : Summable (fun k ↦ ‖eps k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let N : H → H := fun z ↦ (2 : ℝ) • T z - z
  have hN : LipschitzWith 1 N := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp hT
  have hfixN : (Function.fixedPoints N).Nonempty := by
    rwa [show Function.fixedPoints N = Function.fixedPoints T from fixedPoints_two_smul_sub_id]
  let μ : ℕ → ℝ := fun k ↦ lam k / 2
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ by dsimp only [μ]; linarith [(hlam k).1]
  have hμ1 : ∀ k, μ k ≤ 1 := fun k ↦ by dsimp only [μ]; linarith [(hlam k).2]
  have hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ μ k * (1 - μ k) := by
    refine ⟨(γ / 2) ^ 2, sq_pos_of_pos (half_pos hγ0), Eventually.of_forall fun k ↦ ?_⟩
    have h1 : γ / 2 ≤ μ k := by dsimp only [μ]; linarith [(hlam k).1]
    have h2 : γ / 2 ≤ 1 - μ k := by dsimp only [μ]; linarith [(hlam k).2]
    nlinarith [sq (γ / 2)]
  let e : ℕ → H := fun k ↦ lam k • eps k
  have hstep' : ∀ k, x (k + 1) = (1 - μ k) • x k + μ k • N (x k) + e k := fun k ↦ by
    rw [hstep k]
    dsimp only [μ, N, e]
    module
  have he_sum : Summable (fun k ↦ ‖e k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (heps_sum.mul_left 2)
    rw [show e k = lam k • eps k from rfl, norm_smul,
      Real.norm_of_nonneg (by linarith [(hlam k).1])]
    exact mul_le_mul_of_nonneg_right (by linarith [(hlam k).2]) (norm_nonneg _)
  obtain ⟨xStar, ⟨hx_mem, hx_lim⟩, huniq⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_inexactKM hN hfixN hμ0 hμ1 hc hstep' he_sum
  rw [fixedPoints_two_smul_sub_id] at hx_mem
  refine ⟨xStar, ⟨hx_mem, hx_lim⟩, fun y ⟨hy_mem, hy_lim⟩ ↦ huniq y ⟨?_, hy_lim⟩⟩
  rwa [fixedPoints_two_smul_sub_id]

/-- **Combettes's perturbed Krasnoselskii–Mann strong convergence theorem** in a finite-dimensional
real inner product space for a firmly nonexpansive operator `T : H → H`. -/
theorem existsUnique_mem_and_tendsto_perturbedKM_of_isFirmlyNonexpansive
    [FiniteDimensional ℝ H] {T : H → H} (hT : IsFirmlyNonexpansive T)
    (hfix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {lam : ℕ → ℝ} (hlam : ∀ k, γ ≤ lam k ∧ lam k ≤ 2 - γ)
    {eps x : ℕ → H} (hstep : ∀ k, x (k + 1) = x k + lam k • (T (x k) + eps k - x k))
    (heps_sum : Summable (fun k ↦ ‖eps k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_perturbedKM_of_isFirmlyNonexpansive
      hT hfix hγ0 hγ1 hlam hstep heps_sum
  have hx_strong : Tendsto x atTop (𝓝 xStar) :=
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- **Perturbed Krasnoselskii–Mann weak convergence theorem for $\alpha$-averaged operators**:
if `T : H → H` is `α`-averaged (`α ∈ (0, 1)`) with `Fix(T).Nonempty`, `lam k ∈ [γ, α⁻¹ - γ]`
(`0 < γ`, `lam k ≥ 0`), and `∑ ‖eps k‖ < ∞`, then
`x (k + 1) = x k + lam k • (T (x k) + eps k - x k)` converges weakly to a unique fixed point of
`T`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_perturbedKM_of_isAveraged [CompleteSpace H]
    {α : ℝ} {T : H → H} (hT : IsAveraged α T) (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {lam : ℕ → ℝ} (hlam : ∀ k, γ ≤ lam k ∧ lam k ≤ α⁻¹ - γ)
    {eps x : ℕ → H} (hstep : ∀ k, x (k + 1) = x k + lam k • (T (x k) + eps k - x k))
    (heps_sum : Summable (fun k ↦ ‖eps k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨⟨hα0, _⟩, N, hN, hTN⟩ := isAveraged_iff.mp hT
  have hfix_eq : Function.fixedPoints N = Function.fixedPoints T := by
    ext z
    simp only [Function.mem_fixedPoints_iff]
    rw [hTN z]
    constructor
    · intro hz; rw [hz, ← add_smul, sub_add_cancel, one_smul]
    · intro hz
      have h0 : α • (N z - z) = 0 := by
        calc α • (N z - z) = ((1 - α) • z + α • N z) - z := by module
          _ = 0 := by rw [hz, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hα0.ne')
  have hfixN : (Function.fixedPoints N).Nonempty := by rwa [hfix_eq]
  let μ : ℕ → ℝ := fun k ↦ lam k * α
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ mul_nonneg (hγ.le.trans (hlam k).1) hα0.le
  have hμ1 : ∀ k, μ k ≤ 1 := fun k ↦ by
    dsimp only [μ]
    calc lam k * α ≤ (α⁻¹ - γ) * α := mul_le_mul_of_nonneg_right (hlam k).2 hα0.le
      _ = 1 - γ * α := by field_simp [hα0.ne']
      _ ≤ 1 := by linarith [mul_pos hγ hα0]
  have hc : ∃ c > 0, ∀ᶠ k in atTop, c ≤ μ k * (1 - μ k) := by
    refine ⟨(γ * α) ^ 2, sq_pos_of_pos (mul_pos hγ hα0), Eventually.of_forall fun k ↦ ?_⟩
    have h1 : γ * α ≤ μ k := mul_le_mul_of_nonneg_right (hlam k).1 hα0.le
    have h2 : γ * α ≤ 1 - μ k := by
      dsimp only [μ]
      have hle := mul_le_mul_of_nonneg_right (hlam k).2 hα0.le
      rw [sub_mul, inv_mul_cancel₀ hα0.ne'] at hle
      linarith
    have hmul : (γ * α) * (γ * α) ≤ μ k * (1 - μ k) :=
      mul_le_mul h1 h2 (mul_nonneg hγ.le hα0.le) (hμ0 k)
    simpa only [sq] using hmul
  let e : ℕ → H := fun k ↦ lam k • eps k
  have hstep' : ∀ k, x (k + 1) = (1 - μ k) • x k + μ k • N (x k) + e k := fun k ↦ by
    rw [hstep k, hTN (x k)]
    dsimp only [μ, e]
    module
  have he_sum : Summable (fun k ↦ ‖e k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (heps_sum.mul_left (α⁻¹ - γ))
    rw [show e k = lam k • eps k from rfl, norm_smul,
      Real.norm_of_nonneg (hγ.le.trans (hlam k).1)]
    exact mul_le_mul_of_nonneg_right (hlam k).2 (norm_nonneg _)
  obtain ⟨xStar, ⟨hx_mem, hx_lim⟩, huniq⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_inexactKM hN hfixN hμ0 hμ1 hc hstep' he_sum
  rw [hfix_eq] at hx_mem
  refine ⟨xStar, ⟨hx_mem, hx_lim⟩, fun y ⟨hy_mem, hy_lim⟩ ↦ huniq y ⟨?_, hy_lim⟩⟩
  rwa [hfix_eq]

/-- **Finite-dimensional strong convergence of perturbed KM for $\alpha$-averaged operators**. -/
theorem existsUnique_mem_and_tendsto_perturbedKM_of_isAveraged [FiniteDimensional ℝ H]
    {α : ℝ} {T : H → H} (hT : IsAveraged α T) (hfix : (Function.fixedPoints T).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {lam : ℕ → ℝ} (hlam : ∀ k, γ ≤ lam k ∧ lam k ≤ α⁻¹ - γ)
    {eps x : ℕ → H} (hstep : ∀ k, x (k + 1) = x k + lam k • (T (x k) + eps k - x k))
    (heps_sum : Summable (fun k ↦ ‖eps k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_perturbedKM_of_isAveraged
      hT hfix hγ hlam hstep heps_sum
  have hx_strong : Tendsto x atTop (𝓝 xStar) :=
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- **Unit-step inexact fixed-point convergence for $\alpha$-averaged operators**: in a
finite-dimensional real inner product space, `x (k + 1) = T (x k) + eps k` with summable
`∑ ‖eps k‖ < ∞` converges to a unique fixed point of `T`. -/
theorem existsUnique_mem_and_tendsto_of_inexact_isAveraged [FiniteDimensional ℝ H]
    {α : ℝ} {T : H → H} (hT : IsAveraged α T) (hfix : (Function.fixedPoints T).Nonempty)
    {eps x : ℕ → H} (hstep : ∀ k, x (k + 1) = T (x k) + eps k)
    (heps_sum : Summable (fun k ↦ ‖eps k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨⟨hα0, hα1⟩, -⟩ := isAveraged_iff.mp hT
  let γ : ℝ := min (1 / 2) ((α⁻¹ - 1) / 2)
  have h1lt : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
  have hγ : 0 < γ := lt_min (by norm_num) (by linarith)
  have hlam : ∀ _ : ℕ, γ ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ α⁻¹ - γ := fun _ ↦
    ⟨(min_le_left _ _).trans (by norm_num),
      by linarith [min_le_right (1 / 2 : ℝ) ((α⁻¹ - 1) / 2)]⟩
  have hstep' : ∀ k, x (k + 1) = x k + (1 : ℝ) • (T (x k) + eps k - x k) := fun k ↦ by
    rw [hstep k, one_smul]
    abel
  exact existsUnique_mem_and_tendsto_perturbedKM_of_isAveraged
    hT hfix hγ hlam hstep' heps_sum

end PerturbedKMFirmAndAveraged

/-! ### Inexact Metric-Operator Firmly Nonexpansive Convergence -/

section MetricPerturbedKM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma metricNorm_firm_desc {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {T : H → H}
    (hT : MonotoneOperator.IsMetricFirmlyNonexpansive M T) (x : H) {p : H}
    (hp : p ∈ Function.fixedPoints T) :
    MonotoneOperator.metricNorm M (T x - p) ^ 2 +
        MonotoneOperator.metricNorm M (x - T x) ^ 2 ≤
      MonotoneOperator.metricNorm M (x - p) ^ 2 := by
  have hTp : ⟪T x - p, M (T x - p)⟫_ℝ ≤ ⟪T x - p, M (x - p)⟫_ℝ := by
    simpa [Function.mem_fixedPoints_iff.mp hp] using hT x p
  have hinner : 0 ≤ ⟪T x - p, M (x - T x)⟫_ℝ := by
    rw [show x - T x = (x - p) - (T x - p) by abel, map_sub, inner_sub_right]
    linarith
  have hadd := MonotoneOperator.metricNorm_add_sq hM (T x - p) (x - T x)
  rw [show (T x - p) + (x - T x) = x - p by abel] at hadd
  linarith

private lemma isWeaklyDemiclosed_of_isMetricFirmlyNonexpansive {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {T : H → H}
    (hT : MonotoneOperator.IsMetricFirmlyNonexpansive M T) {u : ℕ → H} {z : H}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hres : Tendsto (fun k ↦ u k - T (u k)) atTop (𝓝 0)) :
    z ∈ Function.fixedPoints T := by
  have hT_ne : ∀ a b : H,
      MonotoneOperator.metricNorm M (T a - T b) ≤ MonotoneOperator.metricNorm M (a - b) := by
    intro a b
    have hab := hT a b
    have hcs : ⟪T a - T b, M (a - b)⟫_ℝ ≤
        MonotoneOperator.metricNorm M (T a - T b) * MonotoneOperator.metricNorm M (a - b) :=
      (le_abs_self _).trans (MonotoneOperator.abs_inner_metric_le hM _ _)
    rw [← MonotoneOperator.metricNorm_sq hM] at hab
    nlinarith [MonotoneOperator.metricNorm_nonneg M (T a - T b),
      MonotoneOperator.metricNorm_nonneg M (a - b)]
  let r : ℕ → H := fun k ↦ u k - T (u k)
  have hr_norm : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (r k)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ MonotoneOperator.metricNorm_nonneg M _)
      (fun k ↦ MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM (r k))
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hres).const_mul (Real.sqrt lMax))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  let K : ℝ := Real.sqrt lMax * (max 0 C + ‖z‖)
  have hbound : ∀ k, MonotoneOperator.metricNorm M (u k - z) ≤ K := fun k ↦ by
    refine (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc ‖u k - z‖ ≤ ‖u k‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ max 0 C + ‖z‖ :=
          add_le_add ((hC (u k) (mem_range_self k)).trans (le_max_right _ _)) le_rfl
  have hstep : ∀ k, MonotoneOperator.metricNorm M (z - T z) ^ 2 ≤
      MonotoneOperator.metricNorm M (r k) ^ 2 + 2 * MonotoneOperator.metricNorm M (r k) * K -
        2 * ⟪u k - z, M (z - T z)⟫_ℝ := fun k ↦ by
    have h1 : u k - T z = r k + (T (u k) - T z) := by dsimp only [r]; abel
    have h2 : u k - T z = (u k - z) + (z - T z) := by abel
    have hupper : MonotoneOperator.metricNorm M (u k - T z) ^ 2 ≤
        MonotoneOperator.metricNorm M (r k) ^ 2 +
          2 * MonotoneOperator.metricNorm M (r k) * MonotoneOperator.metricNorm M (u k - z) +
          MonotoneOperator.metricNorm M (u k - z) ^ 2 := by
      rw [h1, MonotoneOperator.metricNorm_add_sq hM]
      have hcs := (le_abs_self _).trans
        (MonotoneOperator.abs_inner_metric_le hM (r k) (T (u k) - T z))
      have hne' := hT_ne (u k) z
      have hmul : 2 * ⟪r k, M (T (u k) - T z)⟫_ℝ ≤
          2 * MonotoneOperator.metricNorm M (r k) * MonotoneOperator.metricNorm M (u k - z) := by
        nlinarith [MonotoneOperator.metricNorm_nonneg M (r k)]
      have hsq : MonotoneOperator.metricNorm M (T (u k) - T z) ^ 2 ≤
          MonotoneOperator.metricNorm M (u k - z) ^ 2 :=
        pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg M _) hne' 2
      linarith
    have hlower : MonotoneOperator.metricNorm M (u k - T z) ^ 2 =
        MonotoneOperator.metricNorm M (u k - z) ^ 2 + 2 * ⟪u k - z, M (z - T z)⟫_ℝ +
          MonotoneOperator.metricNorm M (z - T z) ^ 2 := by
      rw [h2, MonotoneOperator.metricNorm_add_sq hM]
    have hK_le :
        2 * MonotoneOperator.metricNorm M (r k) * MonotoneOperator.metricNorm M (u k - z) ≤
          2 * MonotoneOperator.metricNorm M (r k) * K :=
      mul_le_mul_of_nonneg_left (hbound k)
        (mul_nonneg zero_le_two (MonotoneOperator.metricNorm_nonneg M _))
    linarith
  have hinner : Tendsto (fun k ↦ ⟪u k - z, M (z - T z)⟫_ℝ) atTop (𝓝 0) := by
    let f : StrongDual ℝ H := innerSL ℝ (M (z - T z))
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) f
    have hsub := hf.sub_const (f z)
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    change f (u k) - f z = ⟪u k - z, M (z - T z)⟫_ℝ
    simp only [f, innerSL_apply_apply]
    rw [← inner_sub_right, real_inner_comm]
  have hrhs : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (r k) ^ 2 +
      2 * MonotoneOperator.metricNorm M (r k) * K -
        2 * ⟪u k - z, M (z - T z)⟫_ℝ) atTop (𝓝 0) := by
    simpa using ((hr_norm.pow 2).add ((hr_norm.const_mul 2).mul_const K)).sub (hinner.const_mul 2)
  have hsq_le : MonotoneOperator.metricNorm M (z - T z) ^ 2 ≤ 0 :=
    ge_of_tendsto hrhs (Eventually.of_forall hstep)
  have h0 : MonotoneOperator.metricNorm M (z - T z) = 0 :=
    le_antisymm (by nlinarith [MonotoneOperator.metricNorm_nonneg M (z - T z)])
      (MonotoneOperator.metricNorm_nonneg M _)
  exact ((sub_eq_zero.mp ((MonotoneOperator.metricNorm_eq_zero_iff hM).mp h0)).symm)

private lemma metric_weak_cluster_eq_unique {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {x : ℕ → H} {C : Set H}
    (hdist : ∀ p ∈ C,
      ∃ l ≥ 0, Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x k - p)) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, -, hl₁⟩ := hdist z₁ hz₁
  obtain ⟨l₂, -, hl₂⟩ := hdist z₂ hz₂
  have hdiff : Tendsto
      (fun n ↦ MonotoneOperator.metricNorm M (x n - z₁) ^ 2 -
        MonotoneOperator.metricNorm M (x n - z₂) ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid : ∀ w : H,
      MonotoneOperator.metricNorm M (w - z₁) ^ 2 - MonotoneOperator.metricNorm M (w - z₂) ^ 2 =
        MonotoneOperator.metricNorm M z₁ ^ 2 - MonotoneOperator.metricNorm M z₂ ^ 2 -
          2 * ⟪M (z₁ - z₂), w⟫_ℝ := fun w ↦ by
    rw [MonotoneOperator.metricNorm_sub_sq hM w z₁, MonotoneOperator.metricNorm_sub_sq hM w z₂]
    have hi : ⟪w, M z₁⟫_ℝ - ⟪w, M z₂⟫_ℝ = ⟪M (z₁ - z₂), w⟫_ℝ := by
      rw [← inner_sub_right, ← map_sub, real_inner_comm]
    linarith
  have hφ_in : Tendsto (fun k ↦ ⟪M (z₁ - z₂), x (φ k)⟫_ℝ) atTop (𝓝 ⟪M (z₁ - z₂), z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (M (z₁ - z₂)))
  have hψ_in : Tendsto (fun k ↦ ⟪M (z₁ - z₂), x (ψ k)⟫_ℝ) atTop (𝓝 ⟪M (z₁ - z₂), z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (M (z₁ - z₂)))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 =
      MonotoneOperator.metricNorm M z₁ ^ 2 - MonotoneOperator.metricNorm M z₂ ^ 2 -
        2 * ⟪M (z₁ - z₂), z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 =
      MonotoneOperator.metricNorm M z₁ ^ 2 - MonotoneOperator.metricNorm M z₂ ^ 2 -
        2 * ⟪M (z₁ - z₂), z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, M (z₁ - z₂)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_right]
    linarith
  exact sub_eq_zero.mp ((MonotoneOperator.metricNorm_eq_zero_iff hM).mp
    (by rw [MonotoneOperator.metricNorm_def, hzero, Real.sqrt_zero]))

/-- **Weak Hilbert-space convergence of inexact $M$-firmly nonexpansive iterations**
`x (k + 1) = T (x k) + e k` for a positive-definite metric operator `M` and summable errors
`∑ ‖e k‖ < ∞`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_inexact_isMetricFirmlyNonexpansive
    [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {T : H → H}
    (hT : MonotoneOperator.IsMetricFirmlyNonexpansive M T)
    (hfix : (Function.fixedPoints T).Nonempty) {e x : ℕ → H}
    (hstep : ∀ k, x (k + 1) = T (x k) + e k) (he_sum : Summable (fun k ↦ ‖e k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have heM_sum : Summable (fun k ↦ MonotoneOperator.metricNorm M (e k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ MonotoneOperator.metricNorm_nonneg M _)
      (fun k ↦ MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM (e k))
      (he_sum.mul_left (Real.sqrt lMax))
  have hnorm_step : ∀ p ∈ Function.fixedPoints T, ∀ k,
      MonotoneOperator.metricNorm M (x (k + 1) - p) ≤
        MonotoneOperator.metricNorm M (x k - p) + MonotoneOperator.metricNorm M (e k) := by
    intro p hp k
    have hdesc := metricNorm_firm_desc hM hT (x k) hp
    have hTp_le : MonotoneOperator.metricNorm M (T (x k) - p) ≤
        MonotoneOperator.metricNorm M (x k - p) := by
      nlinarith [sq_nonneg (MonotoneOperator.metricNorm M (x k - T (x k))),
        MonotoneOperator.metricNorm_nonneg M (T (x k) - p),
        MonotoneOperator.metricNorm_nonneg M (x k - p)]
    calc MonotoneOperator.metricNorm M (x (k + 1) - p)
        = MonotoneOperator.metricNorm M ((T (x k) - p) + e k) := by rw [hstep k]; congr 1; abel
      _ ≤ MonotoneOperator.metricNorm M (T (x k) - p) + MonotoneOperator.metricNorm M (e k) :=
          MonotoneOperator.metricNorm_add_le hM _ _
      _ ≤ MonotoneOperator.metricNorm M (x k - p) + MonotoneOperator.metricNorm M (e k) :=
          add_le_add hTp_le le_rfl
  have hdist_lim : ∀ p ∈ Function.fixedPoints T,
      ∃ l ≥ 0, Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x k - p)) atTop (𝓝 l) :=
    fun p hp ↦ (quasi_fejer_additive
      (u := fun k ↦ MonotoneOperator.metricNorm M (x k - p)) (b := fun _ ↦ 0)
      (ε := fun k ↦ MonotoneOperator.metricNorm M (e k))
      (fun _ ↦ MonotoneOperator.metricNorm_nonneg M _) (fun _ ↦ le_rfl)
      (fun _ ↦ MonotoneOperator.metricNorm_nonneg M _)
      (fun k ↦ by simpa only [sub_zero] using hnorm_step p hp k) heM_sum).2.2
  obtain ⟨p₀, hp₀⟩ := hfix
  obtain ⟨M₀, hM₀⟩ := robbins_siegmund_bddAbove
    (u := fun k ↦ MonotoneOperator.metricNorm M (x k - p₀)) (α := fun _ ↦ 0) (b := fun _ ↦ 0)
    (ε := fun k ↦ MonotoneOperator.metricNorm M (e k))
    (MonotoneOperator.metricNorm_nonneg M _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ MonotoneOperator.metricNorm_nonneg M _)
    (fun k ↦ by simpa using hnorm_step p₀ hp₀ k) summable_zero heM_sum
  have hM₀_nn : 0 ≤ M₀ := (MonotoneOperator.metricNorm_nonneg M _).trans (hM₀ (mem_range_self 0))
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
    refine ⟨M₀ / Real.sqrt lMin + ‖p₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : ‖x k - p₀‖ ≤ M₀ / Real.sqrt lMin :=
      (le_div_iff₀' hsp).mpr ((MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM _).trans
        (hM₀ (mem_range_self k)))
    calc ‖x k‖ = ‖(x k - p₀) + p₀‖ := by abel_nf
      _ ≤ ‖x k - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ M₀ / Real.sqrt lMin + ‖p₀‖ := add_le_add h1 le_rfl
  have heM_sq_sum : Summable (fun k ↦ MonotoneOperator.metricNorm M (e k) ^ 2) := by
    have he_lim : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (e k)) atTop (𝓝 0) :=
      heM_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp he_lim).2 1 zero_lt_one)
    refine (summable_nat_add_iff N).mp <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ ?_) ((summable_nat_add_iff N).mpr heM_sum)
    have hle1 : MonotoneOperator.metricNorm M (e (k + N)) ≤ 1 :=
      (hN (k + N) (Nat.le_add_left N k)).le
    nlinarith [MonotoneOperator.metricNorm_nonneg M (e (k + N))]
  have hres_sum : Summable (fun k ↦ MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2) := by
    have hrec_sq : ∀ k, MonotoneOperator.metricNorm M (x (k + 1) - p₀) ^ 2 ≤
        MonotoneOperator.metricNorm M (x k - p₀) ^ 2 -
          MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2 +
          (2 * M₀ * MonotoneOperator.metricNorm M (e k) +
            MonotoneOperator.metricNorm M (e k) ^ 2) := fun k ↦ by
      have hdesc := metricNorm_firm_desc hM hT (x k) hp₀
      have hTbd : MonotoneOperator.metricNorm M (T (x k) - p₀) ≤ M₀ := by
        have hTp : MonotoneOperator.metricNorm M (T (x k) - p₀) ≤
            MonotoneOperator.metricNorm M (x k - p₀) := by
          nlinarith [sq_nonneg (MonotoneOperator.metricNorm M (x k - T (x k))),
            MonotoneOperator.metricNorm_nonneg M (T (x k) - p₀),
            MonotoneOperator.metricNorm_nonneg M (x k - p₀)]
        exact hTp.trans (hM₀ (mem_range_self k))
      have hexp : MonotoneOperator.metricNorm M (x (k + 1) - p₀) ^ 2 ≤
          MonotoneOperator.metricNorm M (T (x k) - p₀) ^ 2 +
            2 * MonotoneOperator.metricNorm M (T (x k) - p₀) *
              MonotoneOperator.metricNorm M (e k) +
            MonotoneOperator.metricNorm M (e k) ^ 2 := by
        rw [hstep k, show T (x k) + e k - p₀ = (T (x k) - p₀) + e k by abel,
          MonotoneOperator.metricNorm_add_sq hM]
        linarith [(le_abs_self _).trans
          (MonotoneOperator.abs_inner_metric_le hM (T (x k) - p₀) (e k))]
      have hcross : 2 * MonotoneOperator.metricNorm M (T (x k) - p₀) *
            MonotoneOperator.metricNorm M (e k) ≤
          2 * M₀ * MonotoneOperator.metricNorm M (e k) := by
        nlinarith [MonotoneOperator.metricNorm_nonneg M (e k)]
      linarith
    exact (quasi_fejer_additive
      (u := fun k ↦ MonotoneOperator.metricNorm M (x k - p₀) ^ 2)
      (b := fun k ↦ MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2)
      (ε := fun k ↦ 2 * M₀ * MonotoneOperator.metricNorm M (e k) +
        MonotoneOperator.metricNorm M (e k) ^ 2)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      (fun k ↦ add_nonneg
        (mul_nonneg (mul_nonneg zero_le_two hM₀_nn) (MonotoneOperator.metricNorm_nonneg M _))
        (sq_nonneg _))
      hrec_sq ((heM_sum.mul_left (2 * M₀)).add heM_sq_sum)).1
  have hresM_zero : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x k - T (x k))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg M _),
        Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hres_sum.tendsto_atTop_zero
  have hres_zero : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (le_div_iff₀' hsp).mpr
      (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM (x k - T (x k)))) ?_
    simpa using hresM_zero.div_const (Real.sqrt lMin)
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ Function.fixedPoints T := fun φ hφ z hz ↦
    isWeaklyDemiclosed_of_isMetricFirmlyNonexpansive hM hT hz (hres_zero.comp hφ.tendsto_atTop)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hilbert_surjective_inclusionInDoubleDual hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ Function.fixedPoints T := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ Function.fixedPoints T := hcluster _ hψ z hlim_z
    have hz_eq : z = xStar :=
      metric_weak_cluster_eq_unique hM hdist_lim hψ hφ₀ hz_mem hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- **Finite-dimensional strong convergence of inexact $M$-firmly nonexpansive iterations**
`x (k + 1) = T (x k) + e k` for a positive-definite metric operator `M` and summable errors
`∑ ‖e k‖ < ∞`. -/
theorem existsUnique_mem_and_tendsto_inexact_isMetricFirmlyNonexpansive
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {T : H → H}
    (hT : MonotoneOperator.IsMetricFirmlyNonexpansive M T)
    (hfix : (Function.fixedPoints T).Nonempty) {e x : ℕ → H}
    (hstep : ∀ k, x (k + 1) = T (x k) + e k) (he_sum : Summable (fun k ↦ ‖e k‖)) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_inexact_isMetricFirmlyNonexpansive
      hM hT hfix hstep he_sum
  have hx_strong : Tendsto x atTop (𝓝 xStar) :=
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

end MetricPerturbedKM

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Nontrivial convergent witness** on any nontrivial finite-dimensional real inner product space
`H`: for `T x = (1 / 2 : ℝ) • x`, `lam k = 1`, `eps k = (1 / 2 : ℝ) ^ k • v` (`v ≠ 0`),
`perturbedKM T lam eps v` converges to the unique fixed point `0`. -/
private theorem exists_nontrivial_perturbedKM_convergent_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H] :
    ∃ (T : H → H) (lam : ℕ → ℝ) (eps : ℕ → H) (x₀ : H),
      IsFirmlyNonexpansive T ∧ (Function.fixedPoints T).Nonempty ∧
      (∀ k, 1 / 2 ≤ lam k ∧ lam k ≤ 2 - 1 / 2) ∧
      Summable (fun k ↦ ‖eps k‖) ∧ x₀ ≠ 0 ∧
      ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
        Tendsto (perturbedKM T lam eps x₀) atTop (𝓝 xStar) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
  let lam : ℕ → ℝ := fun _ ↦ 1
  let eps : ℕ → H := fun k ↦ (1 / 2 : ℝ) ^ k • v
  have hT : IsFirmlyNonexpansive T := isFirmlyNonexpansive_half_smul_id
  have hfix : (Function.fixedPoints T).Nonempty :=
    ⟨0, Function.mem_fixedPoints_iff.mpr (by simp [T])⟩
  have hlam : ∀ k : ℕ, (1 / 2 : ℝ) ≤ lam k ∧ lam k ≤ 2 - 1 / 2 := fun _ ↦ by
    dsimp [lam]; norm_num
  have heps : Summable (fun k ↦ ‖eps k‖) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖v‖) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖v‖
    refine hgeom.congr fun k ↦ ?_
    simp [eps, norm_smul]
  refine ⟨T, lam, eps, v, hT, hfix, hlam, heps, hv, ?_⟩
  exact existsUnique_mem_and_tendsto_perturbedKM_of_isFirmlyNonexpansive
    hT hfix (γ := 1 / 2) (by norm_num) (by norm_num) hlam
    (fun k ↦ perturbedKM_succ T lam eps v k) heps

/-- **Hypothesis sharpness for Combettes's perturbed KM theorem**: on any nontrivial real inner
product space `H`, `T x = -x` is `1`-Lipschitz (so `T - I = -2 I` is weakly demiclosed at `0`)
with nonempty fixed-point set `{0}`, `lam k = 1 ∈ [1 / 2, 2 - 1 / 2]`, and `eps k = 0`, yet
starting at `v ≠ 0` gives the non-convergent alternating sequence `(-1) ^ k • v`. -/
theorem exists_nontrivial_perturbedKM_divergent_of_not_isFirmlyNonexpansive (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (T : H → H) (lam : ℕ → ℝ) (eps : ℕ → H) (x₀ : H),
      LipschitzWith 1 T ∧ MonotoneOperator.IsWeaklyDemiclosedAtZero T ∧
      ¬ IsFirmlyNonexpansive T ∧ (Function.fixedPoints T).Nonempty ∧
      (∀ k, (1 / 2 : ℝ) ≤ lam k ∧ lam k ≤ 2 - 1 / 2) ∧
      Summable (fun k ↦ ‖eps k‖) ∧
      ¬ ∃ xStar : H, Tendsto (perturbedKM T lam eps x₀) atTop (𝓝 xStar) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let T : H → H := fun x ↦ -x
  let lam : ℕ → ℝ := fun _ ↦ 1
  let eps : ℕ → H := fun _ ↦ 0
  have hT_lip : LipschitzWith 1 T := lipschitzWith_one_neg_id
  have hT_demi : MonotoneOperator.IsWeaklyDemiclosedAtZero T := hT_lip.isWeaklyDemiclosedAtZero
  have hT_not_firm : ¬ IsFirmlyNonexpansive T := not_isFirmlyNonexpansive_neg_id
  have hfix : (Function.fixedPoints T).Nonempty :=
    ⟨0, Function.mem_fixedPoints_iff.mpr (by simp [T])⟩
  have hlam : ∀ k : ℕ, (1 / 2 : ℝ) ≤ lam k ∧ lam k ≤ 2 - 1 / 2 := fun _ ↦ by
    dsimp [lam]; norm_num
  have heps : Summable (fun k ↦ ‖eps k‖) := by simp [eps]
  have hval : ∀ k : ℕ, perturbedKM T lam eps v k = ((-1 : ℝ) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [perturbedKM_succ, ih]
      simp only [T, lam, eps, add_zero, one_smul]
      rw [pow_succ, mul_neg_one, neg_smul]
      module
  refine ⟨T, lam, eps, v, hT_lip, hT_demi, hT_not_firm, hfix, hlam, heps, ?_⟩
  rintro ⟨xStar, hlim⟩
  have heven : Tendsto (fun k ↦ perturbedKM T lam eps v (2 * k)) atTop (𝓝 xStar) :=
    hlim.comp (strictMono_mul_left_of_pos (by norm_num : 0 < 2)).tendsto_atTop
  have hodd : Tendsto (fun k ↦ perturbedKM T lam eps v (2 * k + 1)) atTop (𝓝 xStar) :=
    hlim.comp ((strictMono_mul_left_of_pos (by norm_num : 0 < 2)).add_const 1).tendsto_atTop
  have heven_const : (fun k ↦ perturbedKM T lam eps v (2 * k)) = fun _ ↦ v := by
    funext k
    rw [hval (2 * k), pow_mul, neg_one_sq, one_pow, one_smul]
  have hodd_const : (fun k ↦ perturbedKM T lam eps v (2 * k + 1)) = fun _ ↦ -v := by
    funext k
    rw [hval (2 * k + 1), pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_smul]
  rw [heven_const] at heven
  rw [hodd_const] at hodd
  have hv_eq : v = -v :=
    (tendsto_nhds_unique tendsto_const_nhds heven).trans
      (tendsto_nhds_unique hodd tendsto_const_nhds)
  have h2v : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    calc v + v = v + -v := by rw [← hv_eq]
      _ = 0 := add_neg_cancel v
  exact hv ((smul_eq_zero.mp h2v).resolve_left (by norm_num))

end Witnesses

end PaperLib.Optimization
