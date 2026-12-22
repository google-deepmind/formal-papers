/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Topology.Sequences

/-!
# Blankenship–Falk Local Reduction and Inactive Constraint Dropping

This module develops the Blankenship–Falk (1976) and Mitsos (2011) local-reduction (exchange /
outer-approximation) method and inactive-constraint dropping theory for semi-infinite programs
`PaperLib.Optimization.SemiInfiniteProgram X I`, together with explicit hypothesis-sharpness and
period-3 cycling counterexamples.

## Mathematical overview

1. **Exact and `(ε, δ)`-approximate Blankenship–Falk local reduction**:
   `SemiInfiniteProgram.IsApproxLocalReductionSeq` models monotone active-set sequences with
   `ε_k`-optimal relaxed subproblem iterates and `δ_{k+1}`-approximate worst-case cuts, bridging
   equivalently to `VariationalAnalysis.IsOuterApproxSeq`. `SemiInfiniteProgram.IsLocalReductionSeq`
   models the exact algorithm allowing active-set growth to pause once global feasibility is
   certified. Under closedness of `baseSet` and equicontinuity of `constraint`, every iterate
   cluster point is globally optimal, and on compact `baseSet` the relaxed optimal values and
   positive constraint violations converge globally.
2. **Inactive constraint dropping under convexity**:
   Under convexity of `baseSet` and `constraint · u` and strict convexity of `obj`, relaxed and
   global minimizers are unique and removing any *finite* subset `D` of `inactiveSet S x_star`
   preserves optimality of `x_star` on `S \ D` while guaranteeing strict objective increase whenever
   a violated cut is adjoined. On compact convex domains in real normed spaces, Blankenship–Falk
   constraint dropping (`IsConstraintDroppingSeq`) converges globally in both iterates and values.
3. **Hypothesis sharpness and period-3 cycling**:
   `infiniteDropSIP` shows finiteness of `D` is essential even for strictly convex quadratic
   objectives with affine constraints. `cyclingSIP` and its reusable polynomial building blocks
   (`cyclingLagrangeA/B/C`, `cyclingPolyA/B/C`, `cyclingConstraint`) show that omitting constraint
   convexity allows exact constraint dropping to cycle with period `3` (`4, 6, 2, ...`) even when
   `obj` is strongly convex and the full feasible set `[9, 10]` is convex with unique minimizer `9`.

## Main declarations

* `PaperLib.Optimization.SemiInfiniteProgram.IsApproxLocalReductionSeq`,
  `SemiInfiniteProgram.isApproxLocalReductionSeq_iff_isOuterApproxSeq`
* `SemiInfiniteProgram.IsLocalReductionSeq`, `SemiInfiniteProgram.isOptimal_of_worstCase_nonpos`,
  `IsLocalReductionSeq.isOptimal_of_tendsto`, `IsLocalReductionSeq.exists_clusterPt_isOptimal`,
  `IsLocalReductionSeq.tendsto_obj`, `IsLocalReductionSeq.tendsto_max_zero_maxViolation`,
  `IsLocalReductionSeq.tendsto_of_unique_isOptimal`
* `SemiInfiniteProgram.inactiveSet`, `SemiInfiniteProgram.activeSet`,
  `SemiInfiniteProgram.IsConstraintDroppingSeq`,
  `SemiInfiniteProgram.eq_of_isOptimalOn_strictConvexOn`,
  `SemiInfiniteProgram.eq_of_isOptimal_strictConvexOn`,
  `SemiInfiniteProgram.isOptimalOn_diff_of_subset_inactiveSet`,
  `SemiInfiniteProgram.lt_obj_of_subset_diff_inactiveSet`,
  `IsConstraintDroppingSeq.tendsto_of_convex`,
  `IsConstraintDroppingSeq.exists_unique_isOptimal_and_tendsto`
* `PaperLib.Optimization.infiniteDropSIP`, `PaperLib.Optimization.infiniteDropSIP_sharpness`
* `PaperLib.Optimization.cyclingLagrangeA`, `cyclingLagrangeB`, `cyclingLagrangeC`,
  `cyclingPolyA`, `cyclingPolyB`, `cyclingPolyC`, `cyclingConstraint`, `cyclingSIP`,
  `cyclingSIP_isConstraintDroppingSeq`

## References

* Marta Zagorowska et al., arXiv:2303.08540 (2023) (CC BY 4.0). -/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

namespace SemiInfiniteProgram

/-! ### 1. Exact and Approximate Blankenship–Falk Local Reduction -/

section LocalReductionDefs

variable {X I : Type*}

/-- An `(ε, δ)`-approximate Blankenship–Falk / Mitsos local-reduction sequence `(S, x, u)` for a
semi-infinite program `P`: `S` is a monotone sequence of subsets of `P.indexSet`, each `x k` is
`S k`-feasible and `ε k`-optimal on `P.feasibleOn (S k)`, each `u (k + 1) ∈ S (k + 1)` attains the
supremum of `P.constraint (x k)` on `P.indexSet` up to `δ (k + 1)`, and `0 ≤ ε k` with
`ε, δ → 0`. -/
structure IsApproxLocalReductionSeq (P : SemiInfiniteProgram X I) (S : ℕ → Set I)
    (x : ℕ → X) (u : ℕ → I) (ε δ : ℕ → ℝ) : Prop where
  /-- Monotonicity of the active index sets (`S k₁ ⊆ S k₂` for `k₁ ≤ k₂`). -/
  S_mono : Monotone S
  /-- Every active index set is contained in `P.indexSet`. -/
  S_subset : ∀ k, S k ⊆ P.indexSet
  /-- Relaxed feasibility of `x k` on `S k`. -/
  x_feas : ∀ k, P.IsFeasibleOn (S k) (x k)
  /-- Approximate subproblem optimality of `x k` on `P.feasibleOn (S k)` within `ε k`. -/
  x_epsOpt : ∀ k, ∀ y ∈ P.feasibleOn (S k), P.obj (x k) ≤ P.obj y + ε k
  /-- Cut membership `u (k + 1) ∈ S (k + 1)` after iteration `k`. -/
  u_mem : ∀ k, u (k + 1) ∈ S (k + 1)
  /-- Approximate oracle maximality of `u (k + 1)` on `P.indexSet` within `δ (k + 1)`. -/
  u_approxWorst : ∀ k, ∀ v ∈ P.indexSet,
    P.constraint (x k) v ≤ P.constraint (x k) (u (k + 1)) + δ (k + 1)
  /-- Nonnegativity of the master optimality tolerances `ε k`. -/
  eps_nonneg : ∀ k, 0 ≤ ε k
  /-- Vanishing master optimality tolerances `ε k → 0`. -/
  eps_tendsto : Tendsto ε atTop (𝓝 0)
  /-- Vanishing oracle tolerances `δ k → 0`. -/
  delta_tendsto : Tendsto δ atTop (𝓝 0)

/-- Bridge from `SemiInfiniteProgram.IsApproxLocalReductionSeq` to
`VariationalAnalysis.IsOuterApproxSeq`. -/
theorem IsApproxLocalReductionSeq.toIsOuterApproxSeq {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ}
    (h : P.IsApproxLocalReductionSeq S x u ε δ) :
    VariationalAnalysis.IsOuterApproxSeq P.obj (fun i y ↦ P.constraint y i)
      P.baseSet P.indexSet S x u ε δ where
  Sseq_mono := h.S_mono
  Sseq_subset := h.S_subset
  w_mem k := (P.mem_feasibleOn_iff.1 (P.isFeasibleOn_iff.1 (h.x_feas k))).1
  z_mem := h.u_mem
  cut_approx := h.u_approxWorst
  subprob_feas k i hi := (P.mem_feasibleOn_iff.1 (P.isFeasibleOn_iff.1 (h.x_feas k))).2 i hi
  subprob_epsMin k y hyC hyS := h.x_epsOpt k y (P.mem_feasibleOn_iff.2 ⟨hyC, hyS⟩)
  eps_nonneg := h.eps_nonneg
  eps_tendsto := h.eps_tendsto
  delta_tendsto := h.delta_tendsto

/-- Equivalence between `SemiInfiniteProgram.IsApproxLocalReductionSeq` and
`VariationalAnalysis.IsOuterApproxSeq`. -/
theorem isApproxLocalReductionSeq_iff_isOuterApproxSeq {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ} :
    P.IsApproxLocalReductionSeq S x u ε δ ↔
      VariationalAnalysis.IsOuterApproxSeq P.obj (fun i y ↦ P.constraint y i)
        P.baseSet P.indexSet S x u ε δ := by
  refine ⟨IsApproxLocalReductionSeq.toIsOuterApproxSeq, fun h ↦ ?_⟩
  refine
    { S_mono := h.Sseq_mono
      S_subset := h.Sseq_subset
      x_feas := fun k ↦ P.isFeasibleOn_iff.2 (P.mem_feasibleOn_iff.2 ⟨h.w_mem k, h.subprob_feas k⟩)
      x_epsOpt := fun k y hy ↦
        h.subprob_epsMin k y (P.mem_feasibleOn_iff.1 hy).1 (P.mem_feasibleOn_iff.1 hy).2
      u_mem := h.z_mem
      u_approxWorst := h.cut_approx
      eps_nonneg := h.eps_nonneg
      eps_tendsto := h.eps_tendsto
      delta_tendsto := h.delta_tendsto }

/-- An exact Blankenship–Falk local-reduction sequence `(S, x, u)` for `P`: `S` is a monotone
sequence of subsets of `P.indexSet`, each `x k` is globally optimal on `P.feasibleOn (S k)`, each
`u (k + 1)` is a worst-case index of `P` at `x k`, and `u (k + 1) ∈ S (k + 1)` whenever
`0 < P.constraint (x k) (u (k + 1))` (allowing active-set growth to pause once global feasibility is
certified). -/
structure IsLocalReductionSeq (P : SemiInfiniteProgram X I) (S : ℕ → Set I)
    (x : ℕ → X) (u : ℕ → I) : Prop where
  /-- Monotonicity of the active index sets (`S k₁ ⊆ S k₂` for `k₁ ≤ k₂`). -/
  S_mono : Monotone S
  /-- Every active index set is contained in `P.indexSet`. -/
  S_subset : ∀ k, S k ⊆ P.indexSet
  /-- Exact global optimality of `x k` on the `S k`-relaxed subproblem. -/
  x_opt : ∀ k, P.IsOptimalOn (S k) (x k)
  /-- Exact oracle maximality of `u (k + 1)` on `P.indexSet` at `x k`. -/
  u_worst : ∀ k, P.IsWorstCaseIndex (x k) (u (k + 1))
  /-- Cut insertion whenever `x k` violates the worst-case constraint. -/
  u_mem_of_pos : ∀ k, 0 < P.constraint (x k) (u (k + 1)) → u (k + 1) ∈ S (k + 1)

/-- Every exact local-reduction sequence with unconditional cut insertion
`∀ k, u (k + 1) ∈ S (k + 1)` is a `(0, 0)`-approximate local-reduction sequence. -/
theorem IsLocalReductionSeq.toIsApproxLocalReductionSeq {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (h : P.IsLocalReductionSeq S x u)
    (hu : ∀ k, u (k + 1) ∈ S (k + 1)) :
    P.IsApproxLocalReductionSeq S x u (fun _ ↦ 0) (fun _ ↦ 0) where
  S_mono := h.S_mono
  S_subset := h.S_subset
  x_feas k := P.isFeasibleOn_iff.2 (P.isOptimalOn_iff.1 (h.x_opt k)).1
  x_epsOpt k y hy := by simpa only [add_zero] using P.obj_le_of_isOptimalOn (h.x_opt k) hy
  u_mem := hu
  u_approxWorst k v hv := by
    simpa only [add_zero] using isMaxOn_iff.1 (P.isWorstCaseIndex_iff.1 (h.u_worst k)).2 v hv
  eps_nonneg _ := le_rfl
  eps_tendsto := tendsto_const_nhds
  delta_tendsto := tendsto_const_nhds

/-- Finite termination certificate: if `S ⊆ P.indexSet`, `x` is optimal for the `S`-relaxed
subproblem, and a worst-case index `u` at `x` satisfies `P.constraint x u ≤ 0`, then `x` is a
global optimal solution of `P`. -/
theorem isOptimal_of_worstCase_nonpos {P : SemiInfiniteProgram X I} {S : Set I} {x : X} {u : I}
    (hS : S ⊆ P.indexSet) (hx : P.IsOptimalOn S x) (hu : P.IsWorstCaseIndex x u)
    (hle : P.constraint x u ≤ 0) :
    P.IsOptimal x :=
  P.isOptimal_of_isOptimalOn hS hx (P.isFeasible_iff.1
    ((P.isFeasible_iff_of_isWorstCaseIndex hu).2
      ⟨P.feasibleOn_subset_baseSet S (P.isOptimalOn_iff.1 hx).1, hle⟩))

/-- Any index `u` strictly violated at an `S`-feasible point `x` lies outside `S`. -/
theorem not_mem_of_isFeasibleOn_of_pos {P : SemiInfiniteProgram X I} {S : Set I} {x : X} {u : I}
    (hx : P.IsFeasibleOn S x) (hpos : 0 < P.constraint x u) : u ∉ S := fun hu ↦
  not_le_of_gt hpos ((P.mem_feasibleOn_iff.1 (P.isFeasibleOn_iff.1 hx)).2 u hu)

/-- Strict enlargement `S ⊂ insert u S` whenever `x` is `S`-feasible and `0 < P.constraint x u`. -/
theorem ssubset_insert_of_isFeasibleOn_of_pos {P : SemiInfiniteProgram X I} {S : Set I} {x : X}
    {u : I} (hx : P.IsFeasibleOn S x) (hpos : 0 < P.constraint x u) : S ⊂ insert u S :=
  ssubset_insert (P.not_mem_of_isFeasibleOn_of_pos hx hpos)

/-- Strict cut growth and iterate non-repetition for exact Blankenship–Falk local reduction: if
`0 < P.constraint (x k) (u (k + 1))`, then `u (k + 1) ∉ S k`, `S k ⊂ S (k + 1)`, and `x m ≠ x k`
for all `m > k`. -/
theorem IsLocalReductionSeq.not_mem_and_ssubset_of_pos {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u) {k : ℕ}
    (hpos : 0 < P.constraint (x k) (u (k + 1))) :
    u (k + 1) ∉ S k ∧ S k ⊂ S (k + 1) ∧ ∀ m > k, x m ≠ x k := by
  have hx_feas : P.IsFeasibleOn (S k) (x k) :=
    P.isFeasibleOn_iff.2 (P.isOptimalOn_iff.1 (hseq.x_opt k)).1
  have hnot_mem : u (k + 1) ∉ S k := P.not_mem_of_isFeasibleOn_of_pos hx_feas hpos
  have hu_in : u (k + 1) ∈ S (k + 1) := hseq.u_mem_of_pos k hpos
  have hssub : S k ⊂ S (k + 1) :=
    ssubset_iff_subset_ne.2 ⟨hseq.S_mono (Nat.le_succ k), fun heq ↦ hnot_mem (heq ▸ hu_in)⟩
  refine ⟨hnot_mem, hssub, fun m hm hxm ↦ ?_⟩
  have hu_Sm : u (k + 1) ∈ S m := hseq.S_mono (Nat.succ_le_of_lt hm) hu_in
  have hxm_feas :=
    (P.mem_feasibleOn_iff.1 (P.isOptimalOn_iff.1 (hseq.x_opt m)).1).2 (u (k + 1)) hu_Sm
  rw [hxm] at hxm_feas
  exact not_le_of_gt hpos hxm_feas

/-- Monotonicity of relaxed optimal values `k ↦ P.obj (x k)` along an exact local-reduction
sequence. -/
theorem IsLocalReductionSeq.mono_obj {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X}
    {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u) :
    Monotone (fun k ↦ P.obj (x k)) := fun i j hij ↦
  P.obj_le_of_isOptimalOn_of_subset (hseq.S_mono hij) (hseq.x_opt i)
    (P.isOptimalOn_iff.1 (hseq.x_opt j)).1

/-- Lower-bound property: every iterate `x k` of an exact local-reduction sequence achieves an
objective value at most `P.obj y` for any globally feasible `y ∈ P.feasibleSet`. -/
theorem IsLocalReductionSeq.obj_le_of_mem_feasibleSet {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u) (k : ℕ)
    {y : X} (hy : y ∈ P.feasibleSet) :
    P.obj (x k) ≤ P.obj y :=
  P.obj_le_of_isOptimalOn (hseq.x_opt k) (P.feasibleSet_subset_feasibleOn (hseq.S_subset k) hy)

end LocalReductionDefs

section LocalReductionConvergence

private lemma tendsto_comp_of_isCompact_of_subseq {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [PseudoMetricSpace Y] {C : Set X} (hC : IsCompact C)
    {x : ℕ → X} (hx : ∀ k, x k ∈ C) {F : X → Y} {y₀ : Y}
    (hsub : ∀ x₀ ∈ C, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀) → Tendsto (fun j ↦ F (x (φ j))) atTop (𝓝 y₀)) :
    Tendsto (fun k ↦ F (x k)) atTop (𝓝 y₀) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq_nat⟩ := hnot
  obtain ⟨ψ, hψ, hdist⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hfreq_nat)
  obtain ⟨x₀, hx₀C, τ, hτ, hlim⟩ := hC.tendsto_subseq fun m ↦ hx (ψ m)
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.1 (hsub x₀ hx₀C (ψ ∘ τ) (hψ.comp hτ) hlim)) ε hε
  exact not_lt_of_ge (hdist (τ r)) (hr r le_rfl)

private lemma feasible_of_eventually_cut_mem {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {δ : ℕ → ℝ}
    {φ : ℕ → ℕ} {x₀ : X} (hS_sub : ∀ k, S k ⊆ P.indexSet)
    (hx_feas : ∀ k, P.IsFeasibleOn (S k) (x k))
    (hcut : ∀ k, ∀ v ∈ P.indexSet,
      P.constraint (x k) v ≤ P.constraint (x k) (u (k + 1)) + δ (k + 1))
    (hδ : Tendsto δ atTop (𝓝 0)) (hx₀C : x₀ ∈ P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀))
    (hu_ev : ∀ᶠ j in atTop, u (φ j + 1) ∈ S (φ (j + 1))) :
    P.IsFeasible x₀ := by
  have hx_mem : ∀ k, x k ∈ P.baseSet := fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isFeasibleOn_iff.1 (hx_feas k))
  refine P.isFeasible_iff.2 (P.mem_feasibleSet_iff.2 ⟨hx₀C, fun v hv ↦ ?_⟩)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  rw [zero_add]
  obtain ⟨ρ, hρ, hball⟩ :=
    (VariationalAnalysis.isEquicontinuousFamilyOn_iff.1 hequi) x₀ hx₀C (η / 4) (by positivity)
  have hdist_ev : ∀ᶠ j in atTop, dist (x (φ j)) x₀ < ρ := (Metric.tendsto_nhds.1 hlim) ρ hρ
  have hdist_succ_ev : ∀ᶠ j in atTop, dist (x (φ (j + 1))) x₀ < ρ :=
    (tendsto_add_atTop_nat 1).eventually hdist_ev
  have hφ_succ : Tendsto (fun j ↦ φ j + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun j hj ↦ hj.trans ((hφ.id_le j).trans (Nat.le_succ _))⟩
  have hδ_ev : ∀ᶠ j in atTop, δ (φ j + 1) < η / 4 :=
    hφ_succ.eventually (hδ (Iio_mem_nhds (by positivity)))
  obtain ⟨j, hu_in, hj1, hj2, hjδ⟩ :=
    (hu_ev.and (hdist_ev.and (hdist_succ_ev.and hδ_ev))).exists
  have hu_U : u (φ j + 1) ∈ P.indexSet := hS_sub (φ (j + 1)) hu_in
  have h1 := (abs_le.1 (hball (x (φ j)) (hx_mem (φ j)) hj1 v hv)).1
  have h2 := hcut (φ j) v hv
  have h3 := (abs_le.1 (hball (x (φ j)) (hx_mem (φ j)) hj1 (u (φ j + 1)) hu_U)).2
  have h4 := (abs_le.1 (hball (x (φ (j + 1))) (hx_mem (φ (j + 1))) hj2 (u (φ j + 1)) hu_U)).1
  have h5 := (P.mem_feasibleOn_iff.1 (P.isFeasibleOn_iff.1 (hx_feas (φ (j + 1))))).2 _ hu_in
  linarith

private lemma isApproxLocalReductionSeq_isFeasible_of_mem_baseSet {X I : Type*}
    [PseudoMetricSpace X] {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    {ε δ : ℕ → ℝ} {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsApproxLocalReductionSeq S x u ε δ)
    (hx₀C : x₀ ∈ P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsFeasible x₀ :=
  feasible_of_eventually_cut_mem hseq.S_subset hseq.x_feas hseq.u_approxWorst hseq.delta_tendsto
    hx₀C hequi hφ hlim (Eventually.of_forall fun j ↦
      hseq.S_mono (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self j))) (hseq.u_mem (φ j)))

private lemma isApproxLocalReductionSeq_isOptimal_of_mem_baseSet {X I : Type*}
    [PseudoMetricSpace X] {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    {ε δ : ℕ → ℝ} {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsApproxLocalReductionSeq S x u ε δ)
    (hx₀C : x₀ ∈ P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsOptimal x₀ ∧ Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) := by
  have hx_mem : ∀ k, x k ∈ P.baseSet := fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isFeasibleOn_iff.1 (hseq.x_feas k))
  have hfeas : x₀ ∈ P.feasibleSet := P.isFeasible_iff.1
    (isApproxLocalReductionSeq_isFeasible_of_mem_baseSet hseq hx₀C hequi hφ hlim)
  have hobj : Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) :=
    (hf x₀ hx₀C).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j ↦ hx_mem (φ j)⟩)
  have hε_lim : Tendsto (fun j ↦ ε (φ j)) atTop (𝓝 0) :=
    hseq.eps_tendsto.comp hφ.tendsto_atTop
  refine ⟨P.isOptimal_iff.2 ⟨hfeas, isMinOn_iff.2 fun y hy ↦ ?_⟩, hobj⟩
  have hrhs : Tendsto (fun j ↦ P.obj y + ε (φ j)) atTop (𝓝 (P.obj y)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hε_lim
  exact le_of_tendsto_of_tendsto hobj hrhs (Eventually.of_forall fun j ↦
    hseq.x_epsOpt (φ j) y (P.feasibleSet_subset_feasibleOn (hseq.S_subset (φ j)) hy))

private lemma isLocalReductionSeq_isFeasible_of_mem_baseSet {X I : Type*}
    [PseudoMetricSpace X] {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsLocalReductionSeq S x u) (hx₀C : x₀ ∈ P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsFeasible x₀ := by
  have hx_mem : ∀ k, x k ∈ P.baseSet := fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1
  by_cases hfreq : ∃ᶠ j in atTop, P.constraint (x (φ j)) (u (φ j + 1)) ≤ 0
  · refine P.isFeasible_iff.2 (P.mem_feasibleSet_iff.2 ⟨hx₀C, fun v hv ↦ ?_⟩)
    have hlim_v : Tendsto (fun j ↦ P.constraint (x (φ j)) v) atTop (𝓝 (P.constraint x₀ v)) :=
      ((hequi.continuousOn hv) x₀ hx₀C).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j ↦ hx_mem (φ j)⟩)
    have hfreq_v : ∃ᶠ j in atTop, P.constraint (x (φ j)) v ∈ Iic (0 : ℝ) :=
      hfreq.mono fun j hj ↦
        (isMaxOn_iff.1 (P.isWorstCaseIndex_iff.1 (hseq.u_worst (φ j))).2 v hv).trans hj
    exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq_v hlim_v
  · have hev_pos : ∀ᶠ j in atTop, 0 < P.constraint (x (φ j)) (u (φ j + 1)) := by
      simpa only [not_frequently, not_le] using hfreq
    refine feasible_of_eventually_cut_mem (δ := fun _ ↦ 0) hseq.S_subset
      (fun k ↦ P.isFeasibleOn_iff.2 (P.isOptimalOn_iff.1 (hseq.x_opt k)).1)
      (fun k v hv ↦ by
        rw [add_zero]
        exact isMaxOn_iff.1 (P.isWorstCaseIndex_iff.1 (hseq.u_worst k)).2 v hv)
      tendsto_const_nhds hx₀C hequi hφ hlim ?_
    exact hev_pos.mono fun j hj ↦
      hseq.S_mono (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self j))) (hseq.u_mem_of_pos (φ j) hj)

private lemma isLocalReductionSeq_isOptimal_of_mem_baseSet {X I : Type*}
    [PseudoMetricSpace X] {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsLocalReductionSeq S x u) (hx₀C : x₀ ∈ P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsOptimal x₀ ∧ Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) := by
  have hx_mem : ∀ k, x k ∈ P.baseSet := fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1
  have hfeas : x₀ ∈ P.feasibleSet := P.isFeasible_iff.1
    (isLocalReductionSeq_isFeasible_of_mem_baseSet hseq hx₀C hequi hφ hlim)
  have hobj : Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) :=
    (hf x₀ hx₀C).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j ↦ hx_mem (φ j)⟩)
  refine ⟨P.isOptimal_iff.2 ⟨hfeas, isMinOn_iff.2 fun y hy ↦ ?_⟩, hobj⟩
  exact le_of_tendsto hobj (Eventually.of_forall fun j ↦
    hseq.obj_le_of_mem_feasibleSet (φ j) hy)

/-- Cluster-point feasibility for `(ε, δ)`-approximate local reduction under closedness of
`P.baseSet` and equicontinuity of `P.constraint` across `P.indexSet` on `P.baseSet`. -/
theorem IsApproxLocalReductionSeq.isFeasible_of_tendsto {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ}
    {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsApproxLocalReductionSeq S x u ε δ)
    (hC : IsClosed P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsFeasible x₀ :=
  P.isFeasible_iff.2 (P.mem_feasibleSet_iff.2
    (hseq.toIsOuterApproxSeq.mem_and_forall_le_zero_of_tendsto hC hequi hφ hlim))

/-- Cluster-point global optimality and subsequential objective convergence for `(ε, δ)`-approximate
local reduction. -/
theorem IsApproxLocalReductionSeq.isOptimal_of_tendsto {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ}
    {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsApproxLocalReductionSeq S x u ε δ) (hC : IsClosed P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) (hφ : StrictMono φ)
    (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsOptimal x₀ ∧ Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) :=
  isApproxLocalReductionSeq_isOptimal_of_mem_baseSet hseq
    (hseq.toIsOuterApproxSeq.mem_and_forall_le_zero_of_tendsto hC hequi hφ hlim).1 hequi hf hφ hlim

/-- Cluster-point global optimality for `(ε, δ)`-approximate local reduction on compact product
domains `P.baseSet ×ˢ P.indexSet` in metric/pseudometric spaces, discharging equicontinuity via
Heine–Cantor. -/
theorem IsApproxLocalReductionSeq.isOptimal_of_tendsto_of_isCompact_prod {X I : Type*}
    [MetricSpace X] [PseudoMetricSpace I] {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ} {φ : ℕ → ℕ} {x₀ : X}
    (hseq : P.IsApproxLocalReductionSeq S x u ε δ) (hC : IsCompact P.baseSet)
    (hU : IsCompact P.indexSet) (hf : ContinuousOn P.obj P.baseSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsOptimal x₀ ∧ Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) :=
  hseq.isOptimal_of_tendsto hC.isClosed (P.isEquicontinuousFamilyOn_of_isCompact_prod hC hU hg)
    hf hφ hlim

/-- Existence of a globally optimal cluster point for `(ε, δ)`-approximate local reduction on a
compact `P.baseSet`. -/
theorem IsApproxLocalReductionSeq.exists_clusterPt_isOptimal {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ}
    (hseq : P.IsApproxLocalReductionSeq S x u ε δ) (hC : IsCompact P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) :
    ∃ x₀, P.IsOptimal x₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀) := by
  obtain ⟨x₀, hx₀C, φ, hφ, hlim⟩ := hC.tendsto_subseq fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isFeasibleOn_iff.1 (hseq.x_feas k))
  exact ⟨x₀, (isApproxLocalReductionSeq_isOptimal_of_mem_baseSet hseq hx₀C hequi hf hφ hlim).1,
    φ, hφ, hlim⟩

private lemma tendsto_obj_of_subseq_opt {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {x : ℕ → X} {x_star : X}
    (hx_mem : ∀ k, x k ∈ P.baseSet) (hC : IsCompact P.baseSet) (hx_star : P.IsOptimal x_star)
    (hopt : ∀ x₀ ∈ P.baseSet, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀) →
      P.IsOptimal x₀ ∧ Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀))) :
    Tendsto (fun k ↦ P.obj (x k)) atTop (𝓝 (P.obj x_star)) := by
  refine tendsto_comp_of_isCompact_of_subseq hC hx_mem fun x₀ hx₀C φ hφ hlim ↦ ?_
  obtain ⟨hx₀_opt, hobj⟩ := hopt x₀ hx₀C φ hφ hlim
  have heq : P.obj x₀ = P.obj x_star := le_antisymm
    (P.obj_le_of_isOptimal hx₀_opt (P.isOptimal_iff.1 hx_star).1)
    (P.obj_le_of_isOptimal hx_star (P.isOptimal_iff.1 hx₀_opt).1)
  rwa [heq] at hobj

/-- Whole-sequence objective convergence for `(ε, δ)`-approximate local reduction on a compact
`P.baseSet`. -/
theorem IsApproxLocalReductionSeq.tendsto_obj {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ}
    {x_star : X} (hseq : P.IsApproxLocalReductionSeq S x u ε δ) (hC : IsCompact P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) (hx_star : P.IsOptimal x_star) :
    Tendsto (fun k ↦ P.obj (x k)) atTop (𝓝 (P.obj x_star)) :=
  tendsto_obj_of_subseq_opt
    (fun k ↦ P.feasibleOn_subset_baseSet (S k) (P.isFeasibleOn_iff.1 (hseq.x_feas k)))
    hC hx_star fun _ hx₀C _ hφ hlim ↦
      isApproxLocalReductionSeq_isOptimal_of_mem_baseSet hseq hx₀C hequi hf hφ hlim

private lemma tendsto_max_zero_maxViolation_of_subseq_feasible {X I : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace I] {P : SemiInfiniteProgram X I} {x : ℕ → X}
    (hx_mem : ∀ k, x k ∈ P.baseSet) (hC : IsCompact P.baseSet) (hU_ne : P.indexSet.Nonempty)
    (hU : IsCompact P.indexSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    (hfeas : ∀ x₀ ∈ P.baseSet, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀) → P.IsFeasible x₀) :
    Tendsto (fun k ↦ max 0 (P.maxViolation (x k))) atTop (𝓝 0) := by
  have hcont_viol := P.continuousOn_maxViolation_of_isCompact hC hU_ne hU hg
  refine tendsto_comp_of_isCompact_of_subseq (F := fun y ↦ max 0 (P.maxViolation y))
    hC hx_mem fun x₀ hx₀C φ hφ hlim ↦ ?_
  have hx₀_feas : P.IsFeasible x₀ := hfeas x₀ hx₀C φ hφ hlim
  have hslice : ContinuousOn (P.constraint x₀) P.indexSet :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦ ⟨hx₀C, hv⟩
  have hbdd : BddAbove ((P.constraint x₀) '' P.indexSet) :=
    P.bddAbove_constraint_of_isCompact hU hslice
  have hviol_nonpos : P.maxViolation x₀ ≤ 0 :=
    ((P.isFeasible_iff_maxViolation_nonpos hU_ne hbdd).1 hx₀_feas).2
  have hlim_viol : Tendsto (fun j ↦ P.maxViolation (x (φ j))) atTop (𝓝 (P.maxViolation x₀)) :=
    (hcont_viol x₀ hx₀C).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j ↦ hx_mem (φ j)⟩)
  simpa only [max_eq_left hviol_nonpos] using (tendsto_const_nhds (x := (0 : ℝ))).max hlim_viol

/-- Asymptotic decay of positive maximum constraint violation `max 0 (P.maxViolation (x k)) → 0`
for `(ε, δ)`-approximate local reduction on compact `P.baseSet` and nonempty compact `P.indexSet`.
-/
theorem IsApproxLocalReductionSeq.tendsto_max_zero_maxViolation {X I : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace I] {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ}
    (hseq : P.IsApproxLocalReductionSeq S x u ε δ) (hC : IsCompact P.baseSet)
    (hU_ne : P.indexSet.Nonempty) (hU : IsCompact P.indexSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet)) :
    Tendsto (fun k ↦ max 0 (P.maxViolation (x k))) atTop (𝓝 0) :=
  tendsto_max_zero_maxViolation_of_subseq_feasible
    (fun k ↦ P.feasibleOn_subset_baseSet (S k) (P.isFeasibleOn_iff.1 (hseq.x_feas k)))
    hC hU_ne hU hg fun _ hx₀C _ hφ hlim ↦
      isApproxLocalReductionSeq_isFeasible_of_mem_baseSet hseq hx₀C
        (P.isEquicontinuousFamilyOn_of_isCompact_prod hC hU hg) hφ hlim

/-- Cluster-point feasibility for exact Blankenship–Falk local reduction under closedness of
`P.baseSet` and equicontinuity of `P.constraint` across `P.indexSet` on `P.baseSet` (allowing cut
insertion to pause whenever `P.constraint (x k) (u (k + 1)) ≤ 0`). -/
theorem IsLocalReductionSeq.isFeasible_of_tendsto {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsLocalReductionSeq S x u) (hC : IsClosed P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsFeasible x₀ :=
  isLocalReductionSeq_isFeasible_of_mem_baseSet hseq
    (hC.mem_of_tendsto hlim (Eventually.of_forall fun j ↦
      P.feasibleOn_subset_baseSet (S (φ j)) (P.isOptimalOn_iff.1 (hseq.x_opt (φ j))).1))
    hequi hφ hlim

/-- Cluster-point global optimality and subsequential objective convergence for exact
Blankenship–Falk local reduction. -/
theorem IsLocalReductionSeq.isOptimal_of_tendsto {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    {φ : ℕ → ℕ} {x₀ : X} (hseq : P.IsLocalReductionSeq S x u) (hC : IsClosed P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) (hφ : StrictMono φ)
    (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsOptimal x₀ ∧ Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) :=
  isLocalReductionSeq_isOptimal_of_mem_baseSet hseq
    (hC.mem_of_tendsto hlim (Eventually.of_forall fun j ↦
      P.feasibleOn_subset_baseSet (S (φ j)) (P.isOptimalOn_iff.1 (hseq.x_opt (φ j))).1))
    hequi hf hφ hlim

/-- Cluster-point global optimality for exact Blankenship–Falk local reduction on compact product
domains `P.baseSet ×ˢ P.indexSet` in metric/pseudometric spaces, discharging equicontinuity via
Heine–Cantor. -/
theorem IsLocalReductionSeq.isOptimal_of_tendsto_of_isCompact_prod {X I : Type*}
    [MetricSpace X] [PseudoMetricSpace I] {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {φ : ℕ → ℕ} {x₀ : X}
    (hseq : P.IsLocalReductionSeq S x u) (hC : IsCompact P.baseSet) (hU : IsCompact P.indexSet)
    (hf : ContinuousOn P.obj P.baseSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀)) :
    P.IsOptimal x₀ ∧ Tendsto (fun j ↦ P.obj (x (φ j))) atTop (𝓝 (P.obj x₀)) :=
  hseq.isOptimal_of_tendsto hC.isClosed (P.isEquicontinuousFamilyOn_of_isCompact_prod hC hU hg)
    hf hφ hlim

/-- Existence of a globally optimal cluster point for exact Blankenship–Falk local reduction on a
compact `P.baseSet`. -/
theorem IsLocalReductionSeq.exists_clusterPt_isOptimal {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    (hseq : P.IsLocalReductionSeq S x u) (hC : IsCompact P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) :
    ∃ x₀, P.IsOptimal x₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x₀) := by
  obtain ⟨x₀, hx₀C, φ, hφ, hlim⟩ := hC.tendsto_subseq fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1
  exact ⟨x₀, (isLocalReductionSeq_isOptimal_of_mem_baseSet hseq hx₀C hequi hf hφ hlim).1,
    φ, hφ, hlim⟩

/-- Whole-sequence objective convergence from below for exact Blankenship–Falk local reduction on a
compact `P.baseSet`. -/
theorem IsLocalReductionSeq.tendsto_obj {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {x_star : X}
    (hseq : P.IsLocalReductionSeq S x u) (hC : IsCompact P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) (hx_star : P.IsOptimal x_star) :
    Tendsto (fun k ↦ P.obj (x k)) atTop (𝓝 (P.obj x_star)) :=
  tendsto_obj_of_subseq_opt
    (fun k ↦ P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1)
    hC hx_star fun _ hx₀C _ hφ hlim ↦
      isLocalReductionSeq_isOptimal_of_mem_baseSet hseq hx₀C hequi hf hφ hlim

/-- Asymptotic decay of positive maximum constraint violation `max 0 (P.maxViolation (x k)) → 0`
for exact Blankenship–Falk local reduction on compact `P.baseSet` and nonempty compact
`P.indexSet`. -/
theorem IsLocalReductionSeq.tendsto_max_zero_maxViolation {X I : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace I] {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u)
    (hC : IsCompact P.baseSet) (hU_ne : P.indexSet.Nonempty) (hU : IsCompact P.indexSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet)) :
    Tendsto (fun k ↦ max 0 (P.maxViolation (x k))) atTop (𝓝 0) :=
  tendsto_max_zero_maxViolation_of_subseq_feasible
    (fun k ↦ P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1)
    hC hU_ne hU hg fun _ hx₀C _ hφ hlim ↦
      isLocalReductionSeq_isFeasible_of_mem_baseSet hseq hx₀C
        (P.isEquicontinuousFamilyOn_of_isCompact_prod hC hU hg) hφ hlim

/-- Whole-sequence iterate convergence for `(ε, δ)`-approximate local reduction on a compact
`P.baseSet` in a metric space when `x_star` is the unique global optimal solution of `P`. -/
theorem IsApproxLocalReductionSeq.tendsto_of_unique_isOptimal {X I : Type*} [MetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {ε δ : ℕ → ℝ}
    {x_star : X} (hseq : P.IsApproxLocalReductionSeq S x u ε δ) (hC : IsCompact P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) (huniq : ∀ y, P.IsOptimal y → y = x_star) :
    Tendsto x atTop (𝓝 x_star) :=
  tendsto_comp_of_isCompact_of_subseq (F := id) hC
    (fun k ↦ P.feasibleOn_subset_baseSet (S k) (P.isFeasibleOn_iff.1 (hseq.x_feas k)))
    fun x₀ hx₀C _ hφ hlim ↦
      huniq x₀ (isApproxLocalReductionSeq_isOptimal_of_mem_baseSet hseq hx₀C hequi hf hφ hlim).1 ▸
        hlim

/-- Whole-sequence iterate convergence for exact Blankenship–Falk local reduction on a compact
`P.baseSet` in a metric space when `x_star` is the unique global optimal solution of `P`. -/
theorem IsLocalReductionSeq.tendsto_of_unique_isOptimal {X I : Type*} [MetricSpace X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {x_star : X}
    (hseq : P.IsLocalReductionSeq S x u) (hC : IsCompact P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet) (huniq : ∀ y, P.IsOptimal y → y = x_star) :
    Tendsto x atTop (𝓝 x_star) :=
  tendsto_comp_of_isCompact_of_subseq (F := id) hC
    (fun k ↦ P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1)
    fun x₀ hx₀C _ hφ hlim ↦
      huniq x₀ (isLocalReductionSeq_isOptimal_of_mem_baseSet hseq hx₀C hequi hf hφ hlim).1 ▸ hlim

end LocalReductionConvergence

/-! ### 2. Blankenship–Falk Inactive Constraint Dropping -/

section ConstraintDroppingDefs

variable {X I : Type*}

/-- Pointwise strictly inactive constraint index set `{u ∈ S | P.constraint x u < 0}` at `x`. -/
def inactiveSet (P : SemiInfiniteProgram X I) (S : Set I) (x : X) : Set I :=
  {u ∈ S | P.constraint x u < 0}

/-- Definitional unfolding of `SemiInfiniteProgram.inactiveSet`. -/
theorem inactiveSet_def (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    P.inactiveSet S x = {u ∈ S | P.constraint x u < 0} := by rfl

/-- Membership characterization for `SemiInfiniteProgram.inactiveSet`. -/
@[simp, grind =]
theorem mem_inactiveSet_iff {P : SemiInfiniteProgram X I} {S : Set I} {x : X} {u : I} :
    u ∈ P.inactiveSet S x ↔ u ∈ S ∧ P.constraint x u < 0 := by rfl

/-- Pointwise active constraint index set `{u ∈ S | P.constraint x u = 0}` at `x`. -/
def activeSet (P : SemiInfiniteProgram X I) (S : Set I) (x : X) : Set I :=
  {u ∈ S | P.constraint x u = 0}

/-- Definitional unfolding of `SemiInfiniteProgram.activeSet`. -/
theorem activeSet_def (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    P.activeSet S x = {u ∈ S | P.constraint x u = 0} := by rfl

/-- Membership characterization for `SemiInfiniteProgram.activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff {P : SemiInfiniteProgram X I} {S : Set I} {x : X} {u : I} :
    u ∈ P.activeSet S x ↔ u ∈ S ∧ P.constraint x u = 0 := by rfl

/-- Every strictly inactive index in `P.inactiveSet S x` belongs to `S`. -/
theorem inactiveSet_subset (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    P.inactiveSet S x ⊆ S := fun _ hu ↦ hu.1

/-- Every active index in `P.activeSet S x` belongs to `S`. -/
theorem activeSet_subset (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    P.activeSet S x ⊆ S := fun _ hu ↦ hu.1

/-- Disjointness of `P.inactiveSet S x` and `P.activeSet S x`. -/
theorem disjoint_inactiveSet_activeSet (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    Disjoint (P.inactiveSet S x) (P.activeSet S x) :=
  disjoint_left.2 fun _ hin hact ↦ (ne_of_lt hin.2) hact.2

/-- Partition of `S` into strictly inactive and active indices at any `S`-feasible point `x`. -/
theorem inactiveSet_union_activeSet_of_isFeasibleOn {P : SemiInfiniteProgram X I} {S : Set I}
    {x : X} (hx : P.IsFeasibleOn S x) :
    P.inactiveSet S x ∪ P.activeSet S x = S := by
  ext u
  simp only [mem_union, mem_inactiveSet_iff, mem_activeSet_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ ?_⟩
  rcases lt_or_eq_of_le ((P.mem_feasibleOn_iff.1 (P.isFeasibleOn_iff.1 hx)).2 u hu) with hlt | heq
  · exact Or.inl ⟨hu, hlt⟩
  · exact Or.inr ⟨hu, heq⟩

/-- Removing a subset `D ⊆ P.inactiveSet S x` preserves every active constraint index. -/
theorem activeSet_subset_diff_of_subset_inactiveSet {P : SemiInfiniteProgram X I} {S D : Set I}
    {x : X} (hD : D ⊆ P.inactiveSet S x) :
    P.activeSet S x ⊆ S \ D :=
  fun _ hu ↦ ⟨hu.1, fun huD ↦ (ne_of_lt (hD huD).2) hu.2⟩

/-- A Blankenship–Falk constraint-dropping sequence `(S, D, x, u)` for `P`: `S 0` is finite,
every `S k ⊆ P.indexSet`, `D k ⊆ P.inactiveSet (S k) (x k)` is dropped after solving the `S k`
subproblem at `x k`, `S k \ D k ⊆ S (k + 1) ⊆ insert (u (k + 1)) (S k \ D k)` with worst-case
index `u (k + 1)`, and `u (k + 1) ∈ S (k + 1)` whenever `0 < P.constraint (x k) (u (k + 1))`. -/
structure IsConstraintDroppingSeq (P : SemiInfiniteProgram X I) (S D : ℕ → Set I)
    (x : ℕ → X) (u : ℕ → I) : Prop where
  /-- Finiteness of the initial active index set `S 0`. -/
  S_zero_finite : (S 0).Finite
  /-- Containment of every active index set in `P.indexSet`. -/
  S_subset : ∀ k, S k ⊆ P.indexSet
  /-- Only strictly inactive constraints at `x k` may be dropped at step `k`. -/
  D_subset_inactive : ∀ k, D k ⊆ P.inactiveSet (S k) (x k)
  /-- Retention of all undropped constraints `S k \ D k` in `S (k + 1)`. -/
  S_step_lower : ∀ k, S k \ D k ⊆ S (k + 1)
  /-- Upper bound `S (k + 1) ⊆ insert (u (k + 1)) (S k \ D k)` preserving finiteness. -/
  S_step_upper : ∀ k, S (k + 1) ⊆ insert (u (k + 1)) (S k \ D k)
  /-- Exact subproblem optimality of `x k` on `S k`. -/
  x_opt : ∀ k, P.IsOptimalOn (S k) (x k)
  /-- Exact oracle maximality of `u (k + 1)` on `P.indexSet` at `x k`. -/
  u_worst : ∀ k, P.IsWorstCaseIndex (x k) (u (k + 1))
  /-- Insertion of `u (k + 1)` whenever `x k` violates `u (k + 1)`. -/
  u_mem_of_pos : ∀ k, 0 < P.constraint (x k) (u (k + 1)) → u (k + 1) ∈ S (k + 1)

/-- Every active index set `S k` in a `IsConstraintDroppingSeq` is finite. -/
theorem IsConstraintDroppingSeq.finite_S {P : SemiInfiniteProgram X I} {S D : ℕ → Set I}
    {x : ℕ → X} {u : ℕ → I} (hseq : P.IsConstraintDroppingSeq S D x u) :
    ∀ k, (S k).Finite
  | 0 => hseq.S_zero_finite
  | k + 1 => (((hseq.finite_S k).sdiff).insert (u (k + 1))).subset (hseq.S_step_upper k)

/-- Every dropped index set `D k` in a `IsConstraintDroppingSeq` is finite. -/
theorem IsConstraintDroppingSeq.finite_D {P : SemiInfiniteProgram X I} {S D : ℕ → Set I}
    {x : ℕ → X} {u : ℕ → I} (hseq : P.IsConstraintDroppingSeq S D x u) (k : ℕ) :
    (D k).Finite :=
  (hseq.finite_S k).subset ((hseq.D_subset_inactive k).trans (P.inactiveSet_subset (S k) (x k)))

end ConstraintDroppingDefs

section ConvexRedundancy

variable {X I : Type*} [AddCommMonoid X] [Module ℝ X]

/-- Uniqueness of `S`-relaxed optimal solutions when `P.baseSet` and each `P.constraint · u`
(`u ∈ S`) are convex and `P.obj` is strictly convex on `P.baseSet`. -/
theorem eq_of_isOptimalOn_strictConvexOn {P : SemiInfiniteProgram X I} {S : Set I}
    (hC : Convex ℝ P.baseSet) (hf : StrictConvexOn ℝ P.baseSet P.obj)
    (hg : ∀ u ∈ S, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u))
    {x₁ x₂ : X} (hx₁ : P.IsOptimalOn S x₁) (hx₂ : P.IsOptimalOn S x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hfeas₁ := (P.isOptimalOn_iff.1 hx₁).1
  have hfeas₂ := (P.isOptimalOn_iff.1 hx₂).1
  let m : X := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm_feas : m ∈ P.feasibleOn S :=
    P.convex_feasibleOn hC hg hfeas₁ hfeas₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt : P.obj m < (1 / 2 : ℝ) * P.obj x₁ + (1 / 2 : ℝ) * P.obj x₂ := by
    simpa only [smul_eq_mul] using hf.2 (P.feasibleOn_subset_baseSet S hfeas₁)
      (P.feasibleOn_subset_baseSet S hfeas₂) hne (by norm_num) (by norm_num) (by norm_num)
  linarith [P.obj_le_of_isOptimalOn hx₁ hm_feas, P.obj_le_of_isOptimalOn hx₂ hm_feas]

/-- Uniqueness of global optimal solutions of `P` under strict convexity of `P.obj` and convexity
of `P.baseSet` and `P.constraint · u` (`u ∈ P.indexSet`). -/
theorem eq_of_isOptimal_strictConvexOn {P : SemiInfiniteProgram X I}
    (hC : Convex ℝ P.baseSet) (hf : StrictConvexOn ℝ P.baseSet P.obj)
    (hg : ∀ u ∈ P.indexSet, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u))
    {x₁ x₂ : X} (hx₁ : P.IsOptimal x₁) (hx₂ : P.IsOptimal x₂) :
    x₁ = x₂ :=
  P.eq_of_isOptimalOn_strictConvexOn hC hf hg (P.isOptimal_def x₁ ▸ hx₁) (P.isOptimal_def x₂ ▸ hx₂)

private lemma lt_obj_of_mem_feasibleOn_diff_inactiveSet {P : SemiInfiniteProgram X I}
    {S D : Set I} (hC : Convex ℝ P.baseSet) (hf : StrictConvexOn ℝ P.baseSet P.obj)
    (hg : ∀ u ∈ S, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u)) {x_star y : X}
    (hx : P.IsOptimalOn S x_star) (hD_sub : D ⊆ P.inactiveSet S x_star) (hD_fin : D.Finite)
    (hy : y ∈ P.feasibleOn (S \ D)) (hne : y ≠ x_star) :
    P.obj x_star < P.obj y := by
  classical
  by_contra hnot_lt
  have hobj_le : P.obj y ≤ P.obj x_star := le_of_not_gt hnot_lt
  have hx_feas := (P.isOptimalOn_iff.1 hx).1
  have hxC : x_star ∈ P.baseSet := P.feasibleOn_subset_baseSet S hx_feas
  have hyC : y ∈ P.baseSet := P.feasibleOn_subset_baseSet (S \ D) hy
  have hex : ∀ E : Finset I, E ⊆ hD_fin.toFinset →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        ∀ u ∈ E, P.constraint x_star u + t * |P.constraint y u - P.constraint x_star u| ≤ 0 := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨1 / 2, by norm_num, by norm_num,
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert a s _ ih =>
      intro hsub
      obtain ⟨t', ht'0, ht'1, hs⟩ := ih (Finset.insert_subset_iff.1 hsub).2
      have ha_neg : P.constraint x_star a < 0 :=
        (hD_sub (hD_fin.mem_toFinset.1 (Finset.insert_subset_iff.1 hsub).1)).2
      set d := |P.constraint y a - P.constraint x_star a|
      have hd_pos : 0 < 1 + d := by linarith [abs_nonneg (P.constraint y a - P.constraint x_star a)]
      let ta := -P.constraint x_star a / (1 + d)
      refine ⟨min t' ta, lt_min ht'0 (div_pos (by linarith) hd_pos),
        lt_of_le_of_lt (min_le_left _ _) ht'1, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hus
      · have hle1 : min t' ta * d ≤ ta * (1 + d) := mul_le_mul (min_le_right _ _) (by linarith)
          (abs_nonneg _) (div_nonneg (by linarith) hd_pos.le)
        linarith [div_mul_cancel₀ (-P.constraint x_star u) hd_pos.ne']
      · linarith [hs u hus, mul_le_mul_of_nonneg_right (min_le_left t' ta)
          (abs_nonneg (P.constraint y u - P.constraint x_star u))]
  obtain ⟨t, ht_pos, ht_lt1, ht_D⟩ := hex hD_fin.toFinset Subset.rfl
  have h1t_pos : 0 < 1 - t := by linarith
  let z : X := (1 - t) • x_star + t • y
  have hz_feas : z ∈ P.feasibleOn S := by
    refine P.mem_feasibleOn_iff.2 ⟨hC hxC hyC h1t_pos.le ht_pos.le (by ring), fun u hu ↦ ?_⟩
    have hconv_u : P.constraint z u ≤ (1 - t) * P.constraint x_star u + t * P.constraint y u := by
      simpa only [smul_eq_mul] using (hg u hu).2 hxC hyC h1t_pos.le ht_pos.le (by ring)
    by_cases huD : u ∈ D
    · have habs := le_abs_self (P.constraint y u - P.constraint x_star u)
      nlinarith [ht_D u (hD_fin.mem_toFinset.2 huD)]
    · nlinarith [(P.mem_feasibleOn_iff.1 hy).2 u ⟨hu, huD⟩,
        (P.mem_feasibleOn_iff.1 hx_feas).2 u hu]
  have hz_lt : P.obj z < (1 - t) * P.obj x_star + t * P.obj y := by
    simpa only [smul_eq_mul] using hf.2 hxC hyC hne.symm h1t_pos ht_pos (by ring)
  nlinarith [P.obj_le_of_isOptimalOn hx hz_feas]

/-- Finite inactive-constraint redundancy: if `P.baseSet` and each `P.constraint · u` (`u ∈ S`) are
convex, `P.obj` is strictly convex on `P.baseSet`, `x_star` is `S`-optimal, and
`D ⊆ P.inactiveSet S x_star` is finite, then `x_star` remains globally optimal on `S \ D`. -/
theorem isOptimalOn_diff_of_subset_inactiveSet {P : SemiInfiniteProgram X I} {S D : Set I}
    (hC : Convex ℝ P.baseSet) (hf : StrictConvexOn ℝ P.baseSet P.obj)
    (hg : ∀ u ∈ S, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u)) {x_star : X}
    (hx : P.IsOptimalOn S x_star) (hD_sub : D ⊆ P.inactiveSet S x_star) (hD_fin : D.Finite) :
    P.IsOptimalOn (S \ D) x_star := by
  have hx_feas : x_star ∈ P.feasibleOn (S \ D) :=
    P.feasibleOn_anti sdiff_subset (P.isOptimalOn_iff.1 hx).1
  refine P.isOptimalOn_iff.2 ⟨hx_feas, isMinOn_iff.2 fun y hy ↦ ?_⟩
  by_cases hne : y = x_star
  · rw [hne]
  · exact (lt_obj_of_mem_feasibleOn_diff_inactiveSet hC hf hg hx hD_sub hD_fin hy hne).le

/-- Strict objective progress after finite inactive-constraint dropping and cut insertion: if
`x_star` is `S`-optimal, `D ⊆ P.inactiveSet S x_star` is finite, `S \ D ⊆ S'`, `u_new ∈ S'` is
strictly violated at `x_star`, and `y` is `S'`-optimal, then `y ≠ x_star` and
`P.obj x_star < P.obj y`. -/
theorem lt_obj_of_subset_diff_inactiveSet {P : SemiInfiniteProgram X I} {S D S' : Set I}
    (hC : Convex ℝ P.baseSet) (hf : StrictConvexOn ℝ P.baseSet P.obj)
    (hg : ∀ u ∈ S, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u)) {x_star y : X} {u_new : I}
    (hx : P.IsOptimalOn S x_star) (hD_sub : D ⊆ P.inactiveSet S x_star) (hD_fin : D.Finite)
    (hsub : S \ D ⊆ S') (hu_mem : u_new ∈ S') (hu_pos : 0 < P.constraint x_star u_new)
    (hy : P.IsOptimalOn S' y) :
    y ≠ x_star ∧ P.obj x_star < P.obj y := by
  have hy_feas : y ∈ P.feasibleOn S' := (P.isOptimalOn_iff.1 hy).1
  have hne : y ≠ x_star := by
    intro heq
    have hle := (P.mem_feasibleOn_iff.1 hy_feas).2 u_new hu_mem
    rw [heq] at hle
    exact not_le_of_gt hu_pos hle
  exact ⟨hne, lt_obj_of_mem_feasibleOn_diff_inactiveSet hC hf hg hx hD_sub hD_fin
    (P.feasibleOn_anti hsub hy_feas) hne⟩

/-- Monotonicity of relaxed optimal values `k ↦ P.obj (x k)` along a Blankenship–Falk
constraint-dropping sequence under convexity and strict objective convexity. -/
theorem IsConstraintDroppingSeq.mono_obj {P : SemiInfiniteProgram X I} {S D : ℕ → Set I}
    {x : ℕ → X} {u : ℕ → I} (hseq : P.IsConstraintDroppingSeq S D x u)
    (hC : Convex ℝ P.baseSet) (hf : StrictConvexOn ℝ P.baseSet P.obj)
    (hg : ∀ v ∈ P.indexSet, ConvexOn ℝ P.baseSet (fun y ↦ P.constraint y v)) :
    Monotone (fun k ↦ P.obj (x k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hx_diff : P.IsOptimalOn (S k \ D k) (x k) :=
    P.isOptimalOn_diff_of_subset_inactiveSet hC hf (fun v hv ↦ hg v (hseq.S_subset k hv))
      (hseq.x_opt k) (hseq.D_subset_inactive k) (hseq.finite_D k)
  exact P.obj_le_of_isOptimalOn_of_subset (hseq.S_step_lower k) hx_diff
    (P.isOptimalOn_iff.1 (hseq.x_opt (k + 1))).1

/-- Strict step progress `x (k + 1) ≠ x k` and `P.obj (x k) < P.obj (x (k + 1))` at any non-terminal
iteration `0 < P.constraint (x k) (u (k + 1))` of a Blankenship–Falk constraint-dropping sequence.
-/
theorem IsConstraintDroppingSeq.strictMono_step_of_pos {P : SemiInfiniteProgram X I}
    {S D : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsConstraintDroppingSeq S D x u)
    (hC : Convex ℝ P.baseSet) (hf : StrictConvexOn ℝ P.baseSet P.obj)
    (hg : ∀ v ∈ P.indexSet, ConvexOn ℝ P.baseSet (fun y ↦ P.constraint y v)) {k : ℕ}
    (hpos : 0 < P.constraint (x k) (u (k + 1))) :
    x (k + 1) ≠ x k ∧ P.obj (x k) < P.obj (x (k + 1)) :=
  P.lt_obj_of_subset_diff_inactiveSet hC hf (fun v hv ↦ hg v (hseq.S_subset k hv))
    (hseq.x_opt k) (hseq.D_subset_inactive k) (hseq.finite_D k) (hseq.S_step_lower k)
    (hseq.u_mem_of_pos k hpos) hpos (hseq.x_opt (k + 1))

end ConvexRedundancy

section ConstraintDroppingConvergence

/-- Global iterate and value convergence of Blankenship–Falk constraint dropping on a real normed
space under compactness and convexity of `P.baseSet`, strict convexity and continuity of `P.obj`,
convexity and equicontinuity of `P.constraint` across `P.indexSet`, and global optimality of
`x_star`. -/
theorem IsConstraintDroppingSeq.tendsto_of_convex_of_equicontinuous {X I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P : SemiInfiniteProgram X I}
    {S D : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {x_star : X}
    (hseq : P.IsConstraintDroppingSeq S D x u) (hC_comp : IsCompact P.baseSet)
    (hC_conv : Convex ℝ P.baseSet)
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun i y ↦ P.constraint y i) P.indexSet P.baseSet)
    (hf_cont : ContinuousOn P.obj P.baseSet) (hf_strict : StrictConvexOn ℝ P.baseSet P.obj)
    (hg_conv : ∀ v ∈ P.indexSet, ConvexOn ℝ P.baseSet (fun y ↦ P.constraint y v))
    (hx_star : P.IsOptimal x_star) :
    Tendsto x atTop (𝓝 x_star) ∧ Tendsto (fun k ↦ P.obj (x k)) atTop (𝓝 (P.obj x_star)) := by
  have hx_mem : ∀ k, x k ∈ P.baseSet := fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1
  have hx_star_feas : x_star ∈ P.feasibleSet := (P.isOptimal_iff.1 hx_star).1
  have hbound : ∀ k, P.obj (x k) ≤ P.obj x_star := fun k ↦
    P.obj_le_of_isOptimalOn (hseq.x_opt k)
      (P.feasibleSet_subset_feasibleOn (hseq.S_subset k) hx_star_feas)
  let v_bar : ℝ := ⨆ k, P.obj (x k)
  have hv_lim : Tendsto (fun k ↦ P.obj (x k)) atTop (𝓝 v_bar) :=
    tendsto_atTop_ciSup (hseq.mono_obj hC_conv hf_strict hg_conv)
      ⟨P.obj x_star, forall_mem_range.2 hbound⟩
  have hv_le : v_bar ≤ P.obj x_star := ciSup_le hbound
  have hx_lim : Tendsto x atTop (𝓝 x_star) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq_nat⟩ := hnot
    obtain ⟨ψ, hψ, hdist⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hfreq_nat)
    obtain ⟨⟨x_bar, x_hat⟩, ⟨hx_barC, hx_hatC⟩, τ, hτ, hpair_lim⟩ :=
      (hC_comp.prod hC_comp).tendsto_subseq fun j ↦
        (⟨hx_mem (ψ j), hx_mem (ψ j + 1)⟩ : (x (ψ j), x (ψ j + 1)) ∈ P.baseSet ×ˢ P.baseSet)
    let km : ℕ → ℕ := fun m ↦ ψ (τ m)
    have hkm_strict : StrictMono km := hψ.comp hτ
    have hx_bar_lim : Tendsto (fun m ↦ x (km m)) atTop (𝓝 x_bar) :=
      continuous_fst.continuousAt.tendsto.comp hpair_lim
    have hx_hat_lim : Tendsto (fun m ↦ x (km m + 1)) atTop (𝓝 x_hat) :=
      continuous_snd.continuousAt.tendsto.comp hpair_lim
    have hkm_succ : Tendsto (fun m ↦ km m + 1) atTop atTop := tendsto_atTop_atTop.2 fun b ↦
      ⟨b, fun m hm ↦ hm.trans ((hkm_strict.id_le m).trans (Nat.le_succ _))⟩
    have hf_bar : P.obj x_bar = v_bar := tendsto_nhds_unique
      ((hf_cont x_bar hx_barC).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hx_bar_lim, Eventually.of_forall fun m ↦ hx_mem (km m)⟩))
      (hv_lim.comp hkm_strict.tendsto_atTop)
    have hf_hat : P.obj x_hat = v_bar := tendsto_nhds_unique
      ((hf_cont x_hat hx_hatC).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hx_hat_lim, Eventually.of_forall fun m ↦ hx_mem (km m + 1)⟩))
      (hv_lim.comp hkm_succ)
    let w : ℕ → X := fun m ↦ (1 / 2 : ℝ) • x (km m) + (1 / 2 : ℝ) • x (km m + 1)
    let w₀ : X := (1 / 2 : ℝ) • x_bar + (1 / 2 : ℝ) • x_hat
    have hw₀C : w₀ ∈ P.baseSet := hC_conv hx_barC hx_hatC (by norm_num) (by norm_num) (by norm_num)
    have hwC : ∀ m, w m ∈ P.baseSet := fun m ↦
      hC_conv (hx_mem (km m)) (hx_mem (km m + 1)) (by norm_num) (by norm_num) (by norm_num)
    have hw_lim : Tendsto w atTop (𝓝 w₀) :=
      (hx_bar_lim.const_smul (1 / 2 : ℝ)).add (hx_hat_lim.const_smul (1 / 2 : ℝ))
    have hw_ineq : ∀ m, P.obj (x (km m)) ≤ P.obj (w m) := fun m ↦ by
      have hopt_diff := P.isOptimalOn_diff_of_subset_inactiveSet hC_conv hf_strict
        (fun v hv ↦ hg_conv v (hseq.S_subset (km m) hv))
        (hseq.x_opt (km m)) (hseq.D_subset_inactive (km m)) (hseq.finite_D (km m))
      exact P.obj_le_of_isOptimalOn hopt_diff
        (P.convex_feasibleOn (S := S (km m) \ D (km m)) hC_conv
          (fun v hv ↦ hg_conv v (hseq.S_subset (km m) hv.1))
          (P.isOptimalOn_iff.1 hopt_diff).1
          (P.feasibleOn_anti (hseq.S_step_lower (km m))
            (P.isOptimalOn_iff.1 (hseq.x_opt (km m + 1))).1)
          (by norm_num) (by norm_num) (by norm_num))
    have hw₀_ge : v_bar ≤ P.obj w₀ := le_of_tendsto_of_tendsto
      (hv_lim.comp hkm_strict.tendsto_atTop)
      ((hf_cont w₀ hw₀C).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hw_lim, Eventually.of_forall hwC⟩))
      (Eventually.of_forall hw_ineq)
    have hhat_eq : x_hat = x_bar := by
      by_contra hne
      have hlt : P.obj w₀ < (1 / 2 : ℝ) * P.obj x_bar + (1 / 2 : ℝ) * P.obj x_hat := by
        simpa only [smul_eq_mul] using hf_strict.2 hx_barC hx_hatC (Ne.symm hne)
          (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hx_nxt_bar : Tendsto (fun m ↦ x (km m + 1)) atTop (𝓝 x_bar) := hhat_eq ▸ hx_hat_lim
    have hx_bar_feas : x_bar ∈ P.feasibleSet := by
      refine P.mem_feasibleSet_iff.2 ⟨hx_barC, fun v hv ↦ ?_⟩
      by_contra hv_pos; push Not at hv_pos
      obtain ⟨ρ, hρ, hball⟩ := (VariationalAnalysis.isEquicontinuousFamilyOn_iff.1 hequi) x_bar
        hx_barC (P.constraint x_bar v / 4) (by positivity)
      obtain ⟨m, hm₁, hm₂⟩ := (((Metric.tendsto_nhds.1 hx_bar_lim) ρ hρ).and
        ((Metric.tendsto_nhds.1 hx_nxt_bar) ρ hρ)).exists
      have h1 := (abs_le.1 (hball (x (km m)) (hx_mem (km m)) hm₁ v hv)).1
      have h2 := isMaxOn_iff.1 (P.isWorstCaseIndex_iff.1 (hseq.u_worst (km m))).2 v hv
      have hu_in_S : u (km m + 1) ∈ S (km m + 1) := hseq.u_mem_of_pos (km m) (by linarith)
      have hu_in_U : u (km m + 1) ∈ P.indexSet :=
        (P.isWorstCaseIndex_iff.1 (hseq.u_worst (km m))).1
      have h3 := (abs_le.1 (hball (x (km m)) (hx_mem (km m)) hm₁ (u (km m + 1)) hu_in_U)).2
      have h4 := (abs_le.1 (hball (x (km m + 1)) (hx_mem (km m + 1)) hm₂ (u (km m + 1)) hu_in_U)).1
      have h5 :=
        (P.mem_feasibleOn_iff.1 (P.isOptimalOn_iff.1 (hseq.x_opt (km m + 1))).1).2 _ hu_in_S
      linarith
    have hx_bar_opt : P.IsOptimal x_bar := P.isOptimal_iff.2 ⟨hx_bar_feas, isMinOn_iff.2 fun y hy ↦
      (hf_bar.trans_le hv_le).trans (P.obj_le_of_isOptimal hx_star hy)⟩
    rw [P.eq_of_isOptimal_strictConvexOn hC_conv hf_strict hg_conv hx_bar_opt hx_star] at hx_bar_lim
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 hx_bar_lim) ε hε
    exact not_lt_of_ge (hdist (τ m)) (hm m le_rfl)
  exact ⟨hx_lim, (hf_cont x_star (P.feasibleSet_subset_baseSet hx_star_feas)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hx_lim, Eventually.of_forall hx_mem⟩)⟩

/-- Global iterate and value convergence of Blankenship–Falk constraint dropping on compact
`P.baseSet` and compact `P.indexSet` when `P.constraint` is jointly continuous on
`P.baseSet ×ˢ P.indexSet`. -/
theorem IsConstraintDroppingSeq.tendsto_of_convex {X I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace I]
    {P : SemiInfiniteProgram X I} {S D : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} {x_star : X}
    (hseq : P.IsConstraintDroppingSeq S D x u) (hC_comp : IsCompact P.baseSet)
    (hC_conv : Convex ℝ P.baseSet) (hU_comp : IsCompact P.indexSet)
    (hf_cont : ContinuousOn P.obj P.baseSet) (hf_strict : StrictConvexOn ℝ P.baseSet P.obj)
    (hg_cont : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    (hg_conv : ∀ v ∈ P.indexSet, ConvexOn ℝ P.baseSet (fun y ↦ P.constraint y v))
    (hx_star : P.IsOptimal x_star) :
    Tendsto x atTop (𝓝 x_star) ∧ Tendsto (fun k ↦ P.obj (x k)) atTop (𝓝 (P.obj x_star)) :=
  hseq.tendsto_of_convex_of_equicontinuous hC_comp hC_conv
    (P.isEquicontinuousFamilyOn_of_isCompact_prod hC_comp hU_comp hg_cont)
    hf_cont hf_strict hg_conv hx_star

/-- Existence and uniqueness of the global optimal solution `x_star` together with global iterate
and objective convergence of Blankenship–Falk constraint dropping whenever `P.feasibleSet` is
nonempty. -/
theorem IsConstraintDroppingSeq.exists_unique_isOptimal_and_tendsto {X I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace I]
    {P : SemiInfiniteProgram X I} {S D : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    (hseq : P.IsConstraintDroppingSeq S D x u) (hC_comp : IsCompact P.baseSet)
    (hC_conv : Convex ℝ P.baseSet) (hU_comp : IsCompact P.indexSet)
    (hf_cont : ContinuousOn P.obj P.baseSet) (hf_strict : StrictConvexOn ℝ P.baseSet P.obj)
    (hg_cont : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    (hg_conv : ∀ v ∈ P.indexSet, ConvexOn ℝ P.baseSet (fun y ↦ P.constraint y v))
    (hfeas_ne : P.feasibleSet.Nonempty) :
    ∃! x_star, P.IsOptimal x_star ∧
      Tendsto x atTop (𝓝 x_star) ∧ Tendsto (fun k ↦ P.obj (x k)) atTop (𝓝 (P.obj x_star)) := by
  have hequi := P.isEquicontinuousFamilyOn_of_isCompact_prod hC_comp hU_comp hg_cont
  obtain ⟨x_star, hx_star⟩ := P.exists_isOptimal_of_isCompact hC_comp hf_cont
    (fun v hv ↦ hequi.continuousOn hv) hfeas_ne
  refine ⟨x_star, ⟨hx_star, hseq.tendsto_of_convex_of_equicontinuous hC_comp hC_conv hequi
    hf_cont hf_strict hg_conv hx_star⟩, fun y ⟨hy_opt, _, _⟩ ↦ ?_⟩
  exact P.eq_of_isOptimal_strictConvexOn hC_conv hf_strict hg_conv hy_opt hx_star

end ConstraintDroppingConvergence

end SemiInfiniteProgram

/-! ### 3. Hypothesis-Sharpness and Period-3 Cycling Counterexamples -/

section InfiniteDropWitness

/-- Convex semi-infinite program on `ℝ` indexed by `ℕ` witnessing sharpness of `D.Finite` in
`SemiInfiniteProgram.isOptimalOn_diff_of_subset_inactiveSet`: `baseSet = [-1, 1]`,
`obj x = x ^ 2 + 2 * x`, and `constraint x n = -x - 1 / (n + 1)`. -/
noncomputable def infiniteDropSIP : SemiInfiniteProgram ℝ ℕ where
  baseSet := Set.Icc (-1 : ℝ) 1
  indexSet := Set.univ
  obj x := x ^ 2 + 2 * x
  constraint x n := -x - 1 / ((n : ℝ) + 1)

/-- Sharpness of finiteness for inactive-constraint dropping: `infiniteDropSIP` has convex
`baseSet`, strictly convex `obj`, and convex constraints, `0` is globally optimal with every
constraint strictly inactive (`inactiveSet univ 0 = univ`), yet dropping the infinite inactive set
destroys optimality of `0` (`obj (-1) = -1 < 0 = obj 0`). -/
theorem infiniteDropSIP_sharpness :
    Convex ℝ infiniteDropSIP.baseSet ∧
      StrictConvexOn ℝ infiniteDropSIP.baseSet infiniteDropSIP.obj ∧
      (∀ n ∈ infiniteDropSIP.indexSet,
        ConvexOn ℝ infiniteDropSIP.baseSet (fun x ↦ infiniteDropSIP.constraint x n)) ∧
      infiniteDropSIP.IsOptimal 0 ∧
      infiniteDropSIP.inactiveSet infiniteDropSIP.indexSet 0 = infiniteDropSIP.indexSet ∧
      ¬ infiniteDropSIP.IsOptimalOn
          (infiniteDropSIP.indexSet \ infiniteDropSIP.inactiveSet infiniteDropSIP.indexSet 0)
          0 := by
  have hC : Convex ℝ infiniteDropSIP.baseSet := convex_Icc (-1 : ℝ) 1
  have hf : StrictConvexOn ℝ infiniteDropSIP.baseSet infiniteDropSIP.obj :=
    ⟨hC, fun x _ y _ hxy a b ha hb hab ↦ by
      simp only [infiniteDropSIP, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))]⟩
  have hg : ∀ n ∈ infiniteDropSIP.indexSet,
      ConvexOn ℝ infiniteDropSIP.baseSet (fun x ↦ infiniteDropSIP.constraint x n) := fun n _ ↦
    ⟨hC, fun x _ y _ a b _ _ hab ↦ by
      simp only [infiniteDropSIP, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      linarith [show -(a * x + (1 - a) * y) - 1 / ((n : ℝ) + 1) =
        a * (-x - 1 / ((n : ℝ) + 1)) + (1 - a) * (-y - 1 / ((n : ℝ) + 1)) by ring]⟩
  have hopt : infiniteDropSIP.IsOptimal 0 := by
    refine SemiInfiniteProgram.isOptimal_iff.2 ⟨?_, isMinOn_iff.2 fun y hy ↦ ?_⟩
    · refine SemiInfiniteProgram.mem_feasibleSet_iff.2 ⟨⟨by norm_num, by norm_num⟩, fun n _ ↦ ?_⟩
      simp only [infiniteDropSIP, neg_zero, zero_sub, Right.neg_nonpos_iff]; positivity
    · obtain ⟨_, hall⟩ := SemiInfiniteProgram.mem_feasibleSet_iff.1 hy
      have hy_nonneg : 0 ≤ y := by
        by_contra hy_neg
        push Not at hy_neg
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-y))
        have hpos_ny : 0 < -y := neg_pos.2 hy_neg
        have hpos_n1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : 1 < ((n : ℝ) + 1) * (-y) := (div_lt_iff₀ hpos_ny).1 (hn.trans (by linarith))
        have h3 : 1 / ((n : ℝ) + 1) < -y := (div_lt_iff₀ hpos_n1).2 (by linarith)
        have hle := hall n (mem_univ n)
        simp only [infiniteDropSIP] at hle; linarith
      simp only [infiniteDropSIP]; nlinarith
  have hinact :
      infiniteDropSIP.inactiveSet infiniteDropSIP.indexSet 0 = infiniteDropSIP.indexSet := by
    ext n
    simp only [SemiInfiniteProgram.mem_inactiveSet_iff, infiniteDropSIP, mem_univ, true_and,
      iff_true, neg_zero, zero_sub, Left.neg_neg_iff]; positivity
  refine ⟨hC, hf, hg, hopt, hinact, ?_⟩
  rw [hinact, Set.sdiff_self]
  intro hopt_empty
  have hm1_mem : (-1 : ℝ) ∈ infiniteDropSIP.feasibleOn ∅ := by
    rw [infiniteDropSIP.feasibleOn_empty]; exact ⟨le_rfl, by norm_num⟩
  have hle := isMinOn_iff.1 (SemiInfiniteProgram.isOptimalOn_iff.1 hopt_empty).2 (-1) hm1_mem
  simp only [infiniteDropSIP] at hle; norm_num at hle

end InfiniteDropWitness

section CyclingCounterexample

/-- First squared quadratic Lagrange basis weight `(1 / 4) * u ^ 2 * (u - 1) ^ 2` on `{-1, 0, 1}`.
-/
noncomputable def cyclingLagrangeA (u : ℝ) : ℝ := (1 / 4) * u ^ 2 * (u - 1) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.cyclingLagrangeA`. -/
theorem cyclingLagrangeA_def (u : ℝ) :
    cyclingLagrangeA u = (1 / 4) * u ^ 2 * (u - 1) ^ 2 := by rfl

/-- Second squared quadratic Lagrange basis weight `(1 - u ^ 2) ^ 2` on `{-1, 0, 1}`. -/
def cyclingLagrangeB (u : ℝ) : ℝ := (1 - u ^ 2) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.cyclingLagrangeB`. -/
theorem cyclingLagrangeB_def (u : ℝ) : cyclingLagrangeB u = (1 - u ^ 2) ^ 2 := by rfl

/-- Third squared quadratic Lagrange basis weight `(1 / 4) * u ^ 2 * (u + 1) ^ 2` on `{-1, 0, 1}`.
-/
noncomputable def cyclingLagrangeC (u : ℝ) : ℝ := (1 / 4) * u ^ 2 * (u + 1) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.cyclingLagrangeC`. -/
theorem cyclingLagrangeC_def (u : ℝ) :
    cyclingLagrangeC u = (1 / 4) * u ^ 2 * (u + 1) ^ 2 := by rfl

/-- First state polynomial `(x - 2) * (x - 5) * (9 - x)` in the period-3 cycling SIP. -/
def cyclingPolyA (x : ℝ) : ℝ := (x - 2) * (x - 5) * (9 - x)

/-- Definitional unfolding of `PaperLib.Optimization.cyclingPolyA`. -/
theorem cyclingPolyA_def (x : ℝ) : cyclingPolyA x = (x - 2) * (x - 5) * (9 - x) := by rfl

/-- Second state polynomial `(x - 4) * (x - 8) * (9 - x)` in the period-3 cycling SIP. -/
def cyclingPolyB (x : ℝ) : ℝ := (x - 4) * (x - 8) * (9 - x)

/-- Definitional unfolding of `PaperLib.Optimization.cyclingPolyB`. -/
theorem cyclingPolyB_def (x : ℝ) : cyclingPolyB x = (x - 4) * (x - 8) * (9 - x) := by rfl

/-- Third state polynomial `(x - 3) * (x - 6) * (x - 8) * (9 - x)` in the period-3 cycling SIP. -/
def cyclingPolyC (x : ℝ) : ℝ := (x - 3) * (x - 6) * (x - 8) * (9 - x)

/-- Definitional unfolding of `PaperLib.Optimization.cyclingPolyC`. -/
theorem cyclingPolyC_def (x : ℝ) :
    cyclingPolyC x = (x - 3) * (x - 6) * (x - 8) * (9 - x) := by rfl

/-- Smooth polynomial constraint `cyclingConstraint x u` exhibiting period-3 cycling under
Blankenship–Falk inactive constraint dropping when constraint convexity is omitted. -/
noncomputable def cyclingConstraint (x u : ℝ) : ℝ :=
  cyclingLagrangeA u * cyclingPolyA x + cyclingLagrangeB u * cyclingPolyB x +
    cyclingLagrangeC u * cyclingPolyC x

/-- Definitional unfolding of `PaperLib.Optimization.cyclingConstraint`. -/
theorem cyclingConstraint_def (x u : ℝ) :
    cyclingConstraint x u =
      cyclingLagrangeA u * cyclingPolyA x + cyclingLagrangeB u * cyclingPolyB x +
        cyclingLagrangeC u * cyclingPolyC x := by rfl

/-- Nonnegativity of `cyclingLagrangeA`. -/
theorem cyclingLagrangeA_nonneg (u : ℝ) : 0 ≤ cyclingLagrangeA u := by
  rw [cyclingLagrangeA_def]; positivity

/-- Nonnegativity of `cyclingLagrangeB`. -/
theorem cyclingLagrangeB_nonneg (u : ℝ) : 0 ≤ cyclingLagrangeB u := by
  rw [cyclingLagrangeB_def]; positivity

/-- Nonnegativity of `cyclingLagrangeC`. -/
theorem cyclingLagrangeC_nonneg (u : ℝ) : 0 ≤ cyclingLagrangeC u := by
  rw [cyclingLagrangeC_def]; positivity

/-- Upper bound `cyclingLagrangeA u ≤ 1` for `u ∈ [-1, 1]`. -/
theorem cyclingLagrangeA_le_one {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    cyclingLagrangeA u ≤ 1 := by
  rw [cyclingLagrangeA_def]
  nlinarith [show u ^ 2 ≤ 1 by nlinarith [hu.1, hu.2],
    show (u - 1) ^ 2 ≤ 4 by nlinarith [hu.1, hu.2], sq_nonneg u, sq_nonneg (u - 1)]

/-- Upper bound `cyclingLagrangeB u ≤ 1` for `u ∈ [-1, 1]`. -/
theorem cyclingLagrangeB_le_one {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    cyclingLagrangeB u ≤ 1 := by
  rw [cyclingLagrangeB_def]
  nlinarith [show u ^ 2 ≤ 1 by nlinarith [hu.1, hu.2], sq_nonneg u]

/-- Upper bound `cyclingLagrangeC u ≤ 1` for `u ∈ [-1, 1]`. -/
theorem cyclingLagrangeC_le_one {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    cyclingLagrangeC u ≤ 1 := by
  rw [cyclingLagrangeC_def]
  nlinarith [show u ^ 2 ≤ 1 by nlinarith [hu.1, hu.2],
    show (u + 1) ^ 2 ≤ 4 by nlinarith [hu.1, hu.2], sq_nonneg u, sq_nonneg (u + 1)]

@[simp]
theorem cyclingConstraint_neg_one (x : ℝ) : cyclingConstraint x (-1) = cyclingPolyA x := by
  rw [cyclingConstraint_def, cyclingLagrangeA_def, cyclingLagrangeB_def, cyclingLagrangeC_def]; ring

@[simp]
theorem cyclingConstraint_zero (x : ℝ) : cyclingConstraint x 0 = cyclingPolyB x := by
  rw [cyclingConstraint_def, cyclingLagrangeA_def, cyclingLagrangeB_def, cyclingLagrangeC_def]; ring

@[simp]
theorem cyclingConstraint_one (x : ℝ) : cyclingConstraint x 1 = cyclingPolyC x := by
  rw [cyclingConstraint_def, cyclingLagrangeA_def, cyclingLagrangeB_def, cyclingLagrangeC_def]; ring

private lemma cubic_nine_nonpos_iff {a b x : ℝ} (hab : a ≤ b) (hb9 : b < 9)
    (hx : x ∈ Set.Icc (0 : ℝ) 10) :
    (x - a) * (x - b) * (9 - x) ≤ 0 ↔ x ∈ Set.Icc a b ∪ Set.Icc (9 : ℝ) 10 := by
  rw [mem_union, mem_Icc, mem_Icc]
  rcases hx with ⟨_, hx10⟩
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    rcases lt_or_ge x a with h1 | h1
    · have hp : 0 < (x - a) * (x - b) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith [mul_pos hp (show 0 < 9 - x by linarith)]
    · have hb : b < x := hnot.1 h1
      have h9 : x < 9 := by
        by_contra hge9
        exact not_lt_of_ge hx10 (hnot.2 (le_of_not_gt hge9))
      linarith [mul_pos (mul_pos (show 0 < x - a by linarith) (show 0 < x - b by linarith))
        (show 0 < 9 - x by linarith)]
  · rintro (⟨ha, hb⟩ | ⟨h9, _⟩)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)

private lemma cyclingPolyA_nonpos_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10) :
    cyclingPolyA x ≤ 0 ↔ x ∈ Set.Icc (2 : ℝ) 5 ∪ Set.Icc (9 : ℝ) 10 := by
  rw [cyclingPolyA_def]
  exact cubic_nine_nonpos_iff (by norm_num) (by norm_num) hx

private lemma cyclingPolyB_nonpos_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10) :
    cyclingPolyB x ≤ 0 ↔ x ∈ Set.Icc (4 : ℝ) 8 ∪ Set.Icc (9 : ℝ) 10 := by
  rw [cyclingPolyB_def]
  exact cubic_nine_nonpos_iff (by norm_num) (by norm_num) hx

private lemma cyclingPolyC_nonpos_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10) :
    cyclingPolyC x ≤ 0 ↔
      x ∈ Set.Icc (0 : ℝ) 3 ∪ Set.Icc (6 : ℝ) 8 ∪ Set.Icc (9 : ℝ) 10 := by
  have hcub := cubic_nine_nonpos_iff (a := 6) (b := 8) (by norm_num) (by norm_num) hx
  rw [cyclingPolyC_def, show (x - 3) * (x - 6) * (x - 8) * (9 - x) =
    (x - 3) * ((x - 6) * (x - 8) * (9 - x)) by ring]
  rcases le_or_gt x 3 with h3 | h3
  · have hpos : 0 < (x - 6) * (x - 8) * (9 - x) := lt_of_not_ge fun hle ↦ by
      rcases hcub.1 hle with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    exact ⟨fun _ ↦ Or.inl (Or.inl ⟨hx.1, h3⟩),
      fun _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le⟩
  · rw [mul_nonpos_iff, or_iff_left (by rintro ⟨h, _⟩; linarith),
      and_iff_right (show 0 ≤ x - 3 by linarith), hcub]
    exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr,
      fun h ↦ h.elim (fun h1 ↦ h1.elim (fun ⟨_, hle⟩ ↦ absurd hle (not_le_of_gt h3)) Or.inl) Or.inr⟩

/-- One-dimensional polynomial semi-infinite program on `C = [0, 10]` and `U = [-1, 1]` with
strongly convex objective `x ^ 2` and convex full feasible set `[9, 10]` on which Blankenship–Falk
inactive constraint dropping cycles with period `3`. -/
noncomputable def cyclingSIP : SemiInfiniteProgram ℝ ℝ where
  baseSet := Set.Icc (0 : ℝ) 10
  indexSet := Set.Icc (-1 : ℝ) 1
  obj x := x ^ 2
  constraint := cyclingConstraint

/-- Definitional unfolding of `PaperLib.Optimization.cyclingSIP`. -/
theorem cyclingSIP_def :
    cyclingSIP =
      { baseSet := Set.Icc (0 : ℝ) 10
        indexSet := Set.Icc (-1 : ℝ) 1
        obj := fun x ↦ x ^ 2
        constraint := cyclingConstraint } := by rfl

@[simp, grind =]
theorem cyclingSIP_baseSet : cyclingSIP.baseSet = Set.Icc (0 : ℝ) 10 := by rfl

@[simp, grind =]
theorem cyclingSIP_indexSet : cyclingSIP.indexSet = Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
theorem cyclingSIP_obj (x : ℝ) : cyclingSIP.obj x = x ^ 2 := by rfl

@[simp, grind =]
theorem cyclingSIP_constraint (x u : ℝ) :
    cyclingSIP.constraint x u = cyclingConstraint x u := by rfl

/-- The full feasible set of `cyclingSIP` is the compact convex interval `[9, 10]`. -/
theorem cyclingSIP_feasibleSet : cyclingSIP.feasibleSet = Set.Icc (9 : ℝ) 10 := by
  ext x
  rw [SemiInfiniteProgram.mem_feasibleSet_iff, cyclingSIP_baseSet, cyclingSIP_indexSet]
  constructor
  · rintro ⟨hxC, hall⟩
    have hA := (cyclingPolyA_nonpos_iff hxC).1
      (by simpa using hall (-1) ⟨le_rfl, by norm_num⟩)
    have hB := (cyclingPolyB_nonpos_iff hxC).1 (by simpa using hall 0 ⟨by norm_num, by norm_num⟩)
    have hC := (cyclingPolyC_nonpos_iff hxC).1 (by simpa using hall 1 ⟨by norm_num, le_rfl⟩)
    rcases hA with ⟨_, _⟩ | hx9
    · rcases hB with ⟨_, _⟩ | hx9
      · rcases hC with (⟨_, _⟩ | ⟨_, _⟩) | hx9 <;> first | exact hx9 | linarith
      · exact hx9
    · exact hx9
  · rintro ⟨hx9, hx10⟩
    have hxC : x ∈ Set.Icc (0 : ℝ) 10 := ⟨by linarith, hx10⟩
    refine ⟨hxC, fun u _ ↦ ?_⟩
    rw [cyclingSIP_constraint, cyclingConstraint_def]
    exact add_nonpos
      (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (cyclingLagrangeA_nonneg u)
          ((cyclingPolyA_nonpos_iff hxC).2 (Or.inr ⟨hx9, hx10⟩)))
        (mul_nonpos_of_nonneg_of_nonpos (cyclingLagrangeB_nonneg u)
          ((cyclingPolyB_nonpos_iff hxC).2 (Or.inr ⟨hx9, hx10⟩))))
      (mul_nonpos_of_nonneg_of_nonpos (cyclingLagrangeC_nonneg u)
        ((cyclingPolyC_nonpos_iff hxC).2 (Or.inr ⟨hx9, hx10⟩)))

/-- The unique global optimal solution of `cyclingSIP` is `x = 9`. -/
theorem cyclingSIP_isOptimal_iff (x : ℝ) : cyclingSIP.IsOptimal x ↔ x = 9 := by
  rw [SemiInfiniteProgram.isOptimal_iff, cyclingSIP_feasibleSet]
  refine ⟨fun ⟨⟨_, _⟩, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle : x ^ 2 ≤ 9 ^ 2 := isMinOn_iff.1 hmin 9 ⟨le_rfl, by norm_num⟩
    nlinarith
  · subst h
    exact ⟨⟨le_rfl, by norm_num⟩,
      isMinOn_iff.2 fun y ⟨_, _⟩ ↦ by simp only [cyclingSIP_obj]; nlinarith⟩

/-- Period-3 active index sets `S_k` (`{-1, 0}`, `{0, 1}`, `{1, -1}`) for `cyclingSIP`. -/
def cyclingSeqS (k : ℕ) : Set ℝ :=
  if k % 3 = 0 then {-1, 0} else if k % 3 = 1 then {0, 1} else {1, -1}

/-- Period-3 dropped strictly inactive index sets `D_k` (`{-1}`, `{0}`, `{1}`) for `cyclingSIP`. -/
def cyclingSeqD (k : ℕ) : Set ℝ :=
  if k % 3 = 0 then {-1} else if k % 3 = 1 then {0} else {1}

/-- Period-3 primal iterate sequence `x_k` (`4, 6, 2, 4, 6, 2, ...`) for `cyclingSIP`. -/
def cyclingSeqX (k : ℕ) : ℝ :=
  if k % 3 = 0 then 4 else if k % 3 = 1 then 6 else 2

/-- Period-3 worst-case cut sequence `u_m` (`u_1 = 1`, `u_2 = -1`, `u_3 = 0`, ...) for `cyclingSIP`.
-/
def cyclingSeqU (m : ℕ) : ℝ :=
  if m % 3 = 1 then 1 else if m % 3 = 2 then -1 else 0

private lemma cyclingConstraint_four (u : ℝ) :
    cyclingConstraint 4 u = -10 * cyclingLagrangeA u + 40 * cyclingLagrangeC u := by
  rw [cyclingConstraint_def, cyclingPolyA_def, cyclingPolyB_def, cyclingPolyC_def]; ring

private lemma cyclingConstraint_six (u : ℝ) :
    cyclingConstraint 6 u = 12 * cyclingLagrangeA u - 12 * cyclingLagrangeB u := by
  rw [cyclingConstraint_def, cyclingPolyA_def, cyclingPolyB_def, cyclingPolyC_def]; ring

private lemma cyclingConstraint_two (u : ℝ) :
    cyclingConstraint 2 u = 84 * cyclingLagrangeB u - 168 * cyclingLagrangeC u := by
  rw [cyclingConstraint_def, cyclingPolyA_def, cyclingPolyB_def, cyclingPolyC_def]; ring

private lemma pair_step {a b c : ℝ} (hab : a ≠ b) :
    ({b, c} : Set ℝ) = insert c ({a, b} \ {a}) := by
  ext u; simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨Or.inr h1, h1 ▸ hab.symm⟩) Or.inl,
    fun h ↦ h.elim Or.inr fun ⟨h1, hne⟩ ↦ h1.elim (fun ha ↦ absurd ha hne) Or.inl⟩

private lemma cyclingSIP_inactiveSet_pair {a b x : ℝ} (ha : cyclingConstraint x a < 0)
    (hb : cyclingConstraint x b = 0) :
    ({a} : Set ℝ) = cyclingSIP.inactiveSet {a, b} x := by
  ext u
  rw [mem_singleton_iff, SemiInfiniteProgram.mem_inactiveSet_iff, cyclingSIP_constraint,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨Or.inl rfl, ha⟩
  · rintro ⟨rfl | rfl, hlt⟩
    · rfl
    · exact absurd (hb ▸ hlt) (lt_irrefl 0)

private lemma cyclingSIP_isOptimalOn_pair {a b x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx10 : x₀ ≤ 10)
    (ha : cyclingConstraint x₀ a ≤ 0) (hb : cyclingConstraint x₀ b ≤ 0)
    (hlb : ∀ y ∈ Set.Icc (0 : ℝ) 10, cyclingConstraint y a ≤ 0 → cyclingConstraint y b ≤ 0 →
      x₀ ≤ y) :
    cyclingSIP.IsOptimalOn {a, b} x₀ := by
  refine SemiInfiniteProgram.isOptimalOn_iff.2 ⟨?_, isMinOn_iff.2 fun y hy ↦ ?_⟩
  · rw [SemiInfiniteProgram.mem_feasibleOn_iff, cyclingSIP_baseSet]
    refine ⟨⟨hx0, hx10⟩, fun u hu ↦ ?_⟩
    rw [cyclingSIP_constraint]
    rcases mem_insert_iff.1 hu with rfl | hub
    · exact ha
    · exact (mem_singleton_iff.1 hub) ▸ hb
  · obtain ⟨hyC, hall⟩ := SemiInfiniteProgram.mem_feasibleOn_iff.1 hy
    have hle := hlb y hyC (hall a (Or.inl rfl)) (hall b (Or.inr (mem_singleton b)))
    simp only [cyclingSIP_obj]; nlinarith

/-- Exact step update `S_{k+1} = insert u_{k+1} (S_k \ D_k)` for the period-3 cycling sequence. -/
theorem cyclingSeqS_succ (k : ℕ) :
    cyclingSeqS (k + 1) = insert (cyclingSeqU (k + 1)) (cyclingSeqS k \ cyclingSeqD k) := by
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hs : (k + 1) % 3 = 1 := by omega
    simp only [cyclingSeqS, cyclingSeqD, cyclingSeqU, h0, hs, one_ne_zero, ↓reduceIte]
    exact pair_step (by norm_num)
  · have hs : (k + 1) % 3 = 2 := by omega
    simp only [cyclingSeqS, cyclingSeqD, cyclingSeqU, h1, hs, one_ne_zero,
      (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
    exact pair_step (by norm_num)
  · have hs : (k + 1) % 3 = 0 := by omega
    simp only [cyclingSeqS, cyclingSeqD, cyclingSeqU, h2, hs, Nat.zero_ne_one,
      (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), (by decide : (0 : ℕ) ≠ 2), ↓reduceIte]
    exact pair_step (by norm_num)

/-- At every step `k`, `cyclingSeqD k` equals the full strictly inactive set of `cyclingSIP` on
`cyclingSeqS k` at `cyclingSeqX k`. -/
theorem cyclingSeqD_eq_inactiveSet (k : ℕ) :
    cyclingSeqD k = cyclingSIP.inactiveSet (cyclingSeqS k) (cyclingSeqX k) := by
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp only [cyclingSeqD, cyclingSeqS, cyclingSeqX, h0, ↓reduceIte]
    exact cyclingSIP_inactiveSet_pair
      (by rw [cyclingConstraint_neg_one, cyclingPolyA_def]; norm_num)
      (by rw [cyclingConstraint_zero, cyclingPolyB_def]; norm_num)
  · simp only [cyclingSeqD, cyclingSeqS, cyclingSeqX, h1, one_ne_zero, ↓reduceIte]
    exact cyclingSIP_inactiveSet_pair
      (by rw [cyclingConstraint_zero, cyclingPolyB_def]; norm_num)
      (by rw [cyclingConstraint_one, cyclingPolyC_def]; norm_num)
  · simp only [cyclingSeqD, cyclingSeqS, cyclingSeqX, h2, (by decide : (2 : ℕ) ≠ 0),
      (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
    exact cyclingSIP_inactiveSet_pair
      (by rw [cyclingConstraint_one, cyclingPolyC_def]; norm_num)
      (by rw [cyclingConstraint_neg_one, cyclingPolyA_def]; norm_num)

/-- `(cyclingSeqS, cyclingSeqD, cyclingSeqX, cyclingSeqU)` is a genuine Blankenship–Falk
constraint-dropping sequence for `cyclingSIP` (with exact subproblem minimizers and exact worst-case
cuts), yet `cyclingSeqX` fails to converge to any limit (and in particular does not converge to the
unique global minimizer `9`). -/
theorem cyclingSIP_isConstraintDroppingSeq :
    cyclingSIP.IsConstraintDroppingSeq cyclingSeqS cyclingSeqD cyclingSeqX cyclingSeqU ∧
      ¬ Tendsto cyclingSeqX atTop (𝓝 9) ∧
      ¬ ∃ L : ℝ, Tendsto cyclingSeqX atTop (𝓝 L) := by
  have hmod3 : ∀ k : ℕ, k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := fun k ↦ by omega
  have hseq : cyclingSIP.IsConstraintDroppingSeq cyclingSeqS cyclingSeqD cyclingSeqX cyclingSeqU :=
    { S_zero_finite := by
        simp only [cyclingSeqS, Nat.zero_mod, ↓reduceIte]
        exact (finite_singleton 0).insert (-1)
      S_subset := fun k u hu ↦ by
        rcases hmod3 k with h0 | h1 | h2
        · simp only [cyclingSeqS, h0, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hu
          rcases hu with rfl | rfl <;> norm_num [cyclingSIP_indexSet]
        · simp only [cyclingSeqS, h1, one_ne_zero, ↓reduceIte, mem_insert_iff,
            mem_singleton_iff] at hu
          rcases hu with rfl | rfl <;> norm_num [cyclingSIP_indexSet]
        · simp only [cyclingSeqS, h2, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
            ↓reduceIte, mem_insert_iff, mem_singleton_iff] at hu
          rcases hu with rfl | rfl <;> norm_num [cyclingSIP_indexSet]
      D_subset_inactive := fun k ↦ (cyclingSeqD_eq_inactiveSet k).le
      S_step_lower := fun k ↦ by rw [cyclingSeqS_succ]; exact subset_insert _ _
      S_step_upper := fun k ↦ (cyclingSeqS_succ k).le
      x_opt := fun k ↦ by
        rcases hmod3 k with h0 | h1 | h2
        · simp only [cyclingSeqS, cyclingSeqX, h0, ↓reduceIte]
          refine cyclingSIP_isOptimalOn_pair (by norm_num) (by norm_num)
            (by rw [cyclingConstraint_neg_one, cyclingPolyA_def]; norm_num)
            (by rw [cyclingConstraint_zero, cyclingPolyB_def]; norm_num) fun y hyC _ hyB ↦ ?_
          rcases (cyclingPolyB_nonpos_iff hyC).1 (by simpa using hyB) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            linarith
        · simp only [cyclingSeqS, cyclingSeqX, h1, one_ne_zero, ↓reduceIte]
          refine cyclingSIP_isOptimalOn_pair (by norm_num) (by norm_num)
            (by rw [cyclingConstraint_zero, cyclingPolyB_def]; norm_num)
            (by rw [cyclingConstraint_one, cyclingPolyC_def]; norm_num) fun y hyC hyB hyC' ↦ ?_
          rcases (cyclingPolyB_nonpos_iff hyC).1 (by simpa using hyB) with ⟨_, _⟩ | ⟨_, _⟩
          · rcases (cyclingPolyC_nonpos_iff hyC).1 (by simpa using hyC') with
              (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> linarith
          · linarith
        · simp only [cyclingSeqS, cyclingSeqX, h2, (by decide : (2 : ℕ) ≠ 0),
            (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
          refine cyclingSIP_isOptimalOn_pair (by norm_num) (by norm_num)
            (by rw [cyclingConstraint_one, cyclingPolyC_def]; norm_num)
            (by rw [cyclingConstraint_neg_one, cyclingPolyA_def]; norm_num) fun y hyC _ hyA ↦ ?_
          rcases (cyclingPolyA_nonpos_iff hyC).1 (by simpa using hyA) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            linarith
      u_worst := fun k ↦ by
        have hw : ∀ {x₀ u₀ : ℝ}, u₀ ∈ Set.Icc (-1 : ℝ) 1 →
            (∀ v ∈ Set.Icc (-1 : ℝ) 1, cyclingConstraint x₀ v ≤ cyclingConstraint x₀ u₀) →
            cyclingSIP.IsWorstCaseIndex x₀ u₀ := fun hu₀ hmax ↦
          SemiInfiniteProgram.isWorstCaseIndex_iff.2 ⟨hu₀, isMaxOn_iff.2 hmax⟩
        rcases hmod3 k with h0 | h1 | h2
        · have hs : (k + 1) % 3 = 1 := by omega
          simp only [cyclingSeqX, cyclingSeqU, h0, hs, ↓reduceIte]
          refine hw ⟨by norm_num, le_rfl⟩ fun v hv ↦ ?_
          rw [cyclingConstraint_four, cyclingConstraint_one, cyclingPolyC_def]
          linarith [cyclingLagrangeA_nonneg v, cyclingLagrangeC_le_one hv]
        · have hs : (k + 1) % 3 = 2 := by omega
          simp only [cyclingSeqX, cyclingSeqU, h1, hs, one_ne_zero,
            (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
          refine hw ⟨le_rfl, by norm_num⟩ fun v hv ↦ ?_
          rw [cyclingConstraint_six, cyclingConstraint_neg_one, cyclingPolyA_def]
          linarith [cyclingLagrangeB_nonneg v, cyclingLagrangeA_le_one hv]
        · have hs : (k + 1) % 3 = 0 := by omega
          simp only [cyclingSeqX, cyclingSeqU, h2, hs, Nat.zero_ne_one,
            (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
            (by decide : (0 : ℕ) ≠ 2), ↓reduceIte]
          refine hw ⟨by norm_num, by norm_num⟩ fun v hv ↦ ?_
          rw [cyclingConstraint_two, cyclingConstraint_zero, cyclingPolyB_def]
          linarith [cyclingLagrangeC_nonneg v, cyclingLagrangeB_le_one hv]
      u_mem_of_pos := fun k _ ↦ by rw [cyclingSeqS_succ]; exact mem_insert _ _ }
  have hno_lim : ¬ ∃ L : ℝ, Tendsto cyclingSeqX atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hφ0 : StrictMono (fun n : ℕ ↦ 3 * n) := fun a b (hab : a < b) ↦ by dsimp; omega
    have hφ1 : StrictMono (fun n : ℕ ↦ 3 * n + 1) := fun a b (hab : a < b) ↦ by dsimp; omega
    have hlim0 : Tendsto (fun n : ℕ ↦ cyclingSeqX (3 * n)) atTop (𝓝 4) := by
      have heq : (fun n : ℕ ↦ cyclingSeqX (3 * n)) = fun _ ↦ (4 : ℝ) := by
        ext n; simp [cyclingSeqX]
      exact heq ▸ tendsto_const_nhds
    have hlim1 : Tendsto (fun n : ℕ ↦ cyclingSeqX (3 * n + 1)) atTop (𝓝 6) := by
      have heq : (fun n : ℕ ↦ cyclingSeqX (3 * n + 1)) = fun _ ↦ (6 : ℝ) := by
        ext n
        have hm : (3 * n + 1) % 3 = 1 := by omega
        simp [cyclingSeqX, hm]
      exact heq ▸ tendsto_const_nhds
    linarith [tendsto_nhds_unique (hL.comp hφ0.tendsto_atTop) hlim0,
      tendsto_nhds_unique (hL.comp hφ1.tendsto_atTop) hlim1]
  exact ⟨hseq, fun h9 ↦ hno_lim ⟨9, h9⟩, hno_lim⟩

end CyclingCounterexample

end PaperLib.Optimization
