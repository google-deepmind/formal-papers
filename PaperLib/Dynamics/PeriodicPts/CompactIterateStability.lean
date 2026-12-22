/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Real.Sqrt

/-!
# $C^0$-Perturbation Balls and Uniform Iterate Stability on Compact Sets

This module formalizes global and local $C^0$-perturbation balls (`PaperLib.Dynamics.c0Ball`,
`PaperLib.Dynamics.c0BallOn`) on general topological domains bridged to `BoundedContinuousFunction`
metric balls, straight-line homotopies via `AffineMap.lineMap`, uniform displacement lower bounds
on compact sets disjoint from fixed and periodic points, uniform $C^0$-stability of iterates
$g^{[k]}$ on compact sets in proper normed spaces (deriving global stability directly from
compact-domain stability), strictly decreasing preorder dynamics without periodic points, and the
unbounded 1D shift counterexample $f(x) = x - (1 + x^2)^{-1}$
(`PaperLib.Dynamics.unboundedShiftMap`) witnessing the necessity of compactness. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.c0Ball`, `PaperLib.Dynamics.c0BallOn`: global and local $C^0$-perturbation
  balls for maps $X \to E$.
- `PaperLib.Dynamics.unboundedShiftMap`: the 1D shift counterexample
  $x \mapsto x - (1 + x^2)^{-1}$ on $\mathbb{R}$.

## Main results

- `PaperLib.Dynamics.coe_mem_c0Ball_of_mem_ball`,
  `PaperLib.Dynamics.coe_mem_c0Ball_iff_mem_ball`, `PaperLib.Dynamics.convex_c0Ball`,
  `PaperLib.Dynamics.convex_c0BallOn`, `PaperLib.Dynamics.lineMap_mem_c0Ball`,
  `PaperLib.Dynamics.lineMap_mem_c0BallOn`, `PaperLib.Dynamics.continuous_lineMap`,
  `PaperLib.Dynamics.continuousOn_lineMap`: `BoundedContinuousFunction` metric ball bridges,
  convexity, and joint continuity of `AffineMap.lineMap`.
- `PaperLib.Dynamics.exists_pos_le_norm_sub_of_disjoint`,
  `PaperLib.Dynamics.exists_pos_le_norm_sub_iterate_Icc_of_disjoint`,
  `PaperLib.Dynamics.exists_isCompact_and_pos_norm_iterate_sub_lt`,
  `PaperLib.Dynamics.exists_pos_norm_iterate_sub_lt`,
  `PaperLib.Dynamics.exists_isCompact_and_pos_forall_Icc_norm_iterate_sub_lt`,
  `PaperLib.Dynamics.exists_pos_forall_Icc_norm_iterate_sub_lt`,
  `PaperLib.Dynamics.biUnion_fixedPoints_iterate_inter_closure_subset_of_norm_iterate_sub_lt`,
  `PaperLib.Dynamics.exists_isCompact_c0BallOn_biUnion_fixedPoints_iterate_subset`,
  `PaperLib.Dynamics.exists_c0Ball_biUnion_fixedPoints_iterate_subset`,
  `PaperLib.Dynamics.exists_c0BallOn_fixedPoints_subset_of_isCompact`: uniform displacement lower
  bounds and compact-domain / global $C^0$-stability of iterates and periodic loci.
- `PaperLib.Dynamics.iterate_lt_self_of_forall_lt`,
  `PaperLib.Dynamics.fixedPoints_iterate_eq_empty_of_forall_lt`,
  `PaperLib.Dynamics.periodicPts_eq_empty_of_forall_lt`,
  `PaperLib.Dynamics.continuous_unboundedShiftMap`,
  `PaperLib.Dynamics.fixedPoints_iterate_unboundedShiftMap`,
  `PaperLib.Dynamics.periodicPts_unboundedShiftMap`,
  `PaperLib.Dynamics.exists_fixedPoint_unboundedShiftMap_add`: strictly decreasing preorder maps
  without periodic points and the 1D shift counterexample on $\mathbb{R}$.

## References

* [A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical
  Systems*][katok_hasselblatt_1995], Cambridge University Press, 1995,
  doi:10.1017/cbo9780511809187.
* [M. Brin and G. Stuck, *Introduction to Dynamical Systems*][brin_stuck_2002], Cambridge
  University Press, 2002, doi:10.1017/cbo9780511755316.
* Yihan Wang, *On an existence problem of periodic points in intervals whose images cover
  themselves*, arXiv:2205.07225 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

section C0PerturbationBallsAndLineMap

open Set Metric
open scoped BoundedContinuousFunction

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

/-- The global $C^0$-ball of radius $\delta$ around $f : X \to E$, consisting of continuous maps
$g : X \to E$ satisfying $\|g(x) - f(x)\| < \delta$ for all $x \in X$. -/
@[expose] def c0Ball (f : X → E) (δ : ℝ) : Set (X → E) :=
  {g : X → E | Continuous g ∧ ∀ x, ‖g x - f x‖ < δ}

/-- Membership characterization for `PaperLib.Dynamics.c0Ball`. -/
@[grind =]
theorem mem_c0Ball {f g : X → E} {δ : ℝ} :
    g ∈ c0Ball f δ ↔ Continuous g ∧ ∀ x, ‖g x - f x‖ < δ :=
  Iff.rfl

/-- The local $C^0$-ball of radius $\delta$ around $f : X \to E$ on a subset $S \subseteq X$,
consisting of maps $g : X \to E$ continuous on $S$ and satisfying $\|g(x) - f(x)\| < \delta$ for
all $x \in S$. -/
@[expose] def c0BallOn (f : X → E) (S : Set X) (δ : ℝ) : Set (X → E) :=
  {g : X → E | ContinuousOn g S ∧ ∀ x ∈ S, ‖g x - f x‖ < δ}

/-- Membership characterization for `PaperLib.Dynamics.c0BallOn`. -/
@[grind =]
theorem mem_c0BallOn {f g : X → E} {S : Set X} {δ : ℝ} :
    g ∈ c0BallOn f S δ ↔ ContinuousOn g S ∧ ∀ x ∈ S, ‖g x - f x‖ < δ :=
  Iff.rfl

/-- Every bounded continuous map $g \in B(f, \delta) \subseteq (X \to_b E)$ coerces to an element
of `PaperLib.Dynamics.c0Ball`. -/
theorem coe_mem_c0Ball_of_mem_ball {f g : X →ᵇ E} {δ : ℝ} (hg : g ∈ Metric.ball f δ) :
    (g : X → E) ∈ c0Ball (f : X → E) δ :=
  ⟨g.continuous, fun x ↦ by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist x) (mem_ball.mp hg)⟩

/-- On a nonempty compact topological space $X$, a bounded continuous map $g : X \to_b E$ coerces
into `PaperLib.Dynamics.c0Ball` if and only if $g \in B(f, \delta)$ in $X \to_b E$. -/
theorem coe_mem_c0Ball_iff_mem_ball [Nonempty X] [CompactSpace X] (f g : X →ᵇ E) (δ : ℝ) :
    (g : X → E) ∈ c0Ball (f : X → E) δ ↔ g ∈ Metric.ball f δ := by
  simp only [mem_c0Ball, g.continuous, true_and, mem_ball,
    BoundedContinuousFunction.dist_lt_iff_of_nonempty_compact, dist_eq_norm]

/-- Every map in `PaperLib.Dynamics.c0Ball` belongs to `PaperLib.Dynamics.c0BallOn` for any
subset $S \subseteq X$. -/
theorem c0Ball_subset_c0BallOn (f : X → E) (S : Set X) (δ : ℝ) :
    c0Ball f δ ⊆ c0BallOn f S δ :=
  fun _ ⟨hg_cont, hg_norm⟩ ↦ ⟨hg_cont.continuousOn, fun x _ ↦ hg_norm x⟩

/-- Monotonicity of `PaperLib.Dynamics.c0Ball` in the radius $\delta$. -/
@[gcongr]
theorem c0Ball_mono {f : X → E} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    c0Ball f δ₁ ⊆ c0Ball f δ₂ :=
  fun _ ⟨hg_cont, hg_norm⟩ ↦ ⟨hg_cont, fun x ↦ lt_of_lt_of_le (hg_norm x) hδ⟩

/-- Monotonicity of `PaperLib.Dynamics.c0BallOn` in the radius $\delta$. -/
@[gcongr]
theorem c0BallOn_mono {f : X → E} {S : Set X} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    c0BallOn f S δ₁ ⊆ c0BallOn f S δ₂ :=
  fun _ ⟨hg_cont, hg_norm⟩ ↦ ⟨hg_cont, fun x hx ↦ lt_of_lt_of_le (hg_norm x hx) hδ⟩

/-- Antitonicity of `PaperLib.Dynamics.c0BallOn` in the domain $S \subseteq X$. -/
@[gcongr]
theorem c0BallOn_anti_set {f : X → E} {S₁ S₂ : Set X} {δ : ℝ} (hS : S₁ ⊆ S₂) :
    c0BallOn f S₂ δ ⊆ c0BallOn f S₁ δ :=
  fun _ ⟨hg_cont, hg_norm⟩ ↦ ⟨hg_cont.mono hS, fun x hx ↦ hg_norm x (hS hx)⟩

/-- A continuous map $f : X \to E$ belongs to `PaperLib.Dynamics.c0Ball` whenever $\delta > 0$. -/
theorem self_mem_c0Ball {f : X → E} {δ : ℝ} (hf : Continuous f) (hδ : 0 < δ) :
    f ∈ c0Ball f δ :=
  ⟨hf, fun _ ↦ by simpa using hδ⟩

/-- A map $f : X \to E$ continuous on $S$ belongs to `PaperLib.Dynamics.c0BallOn` whenever
$\delta > 0$. -/
theorem self_mem_c0BallOn {f : X → E} {S : Set X} {δ : ℝ} (hf : ContinuousOn f S) (hδ : 0 < δ) :
    f ∈ c0BallOn f S δ :=
  ⟨hf, fun _ _ ↦ by simpa using hδ⟩

/-- Non-tautology witness for `PaperLib.Dynamics.c0Ball`: on a nonempty space $X$, when
$\delta \le 0$, no map belongs to `PaperLib.Dynamics.c0Ball`. -/
theorem not_mem_c0Ball_of_nonpos [Nonempty X] {f g : X → E} {δ : ℝ} (hδ : δ ≤ 0) :
    g ∉ c0Ball f δ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro ⟨_, hg_norm⟩
  exact not_lt_of_ge (norm_nonneg _) (lt_of_lt_of_le (hg_norm x₀) hδ)

/-- Non-tautology witness for `PaperLib.Dynamics.c0BallOn`: when $S$ is nonempty and
$\delta \le 0$, no map belongs to `PaperLib.Dynamics.c0BallOn`. -/
theorem not_mem_c0BallOn_of_nonpos {f g : X → E} {S : Set X} {δ : ℝ}
    (hS : S.Nonempty) (hδ : δ ≤ 0) :
    g ∉ c0BallOn f S δ := by
  rcases hS with ⟨x₀, hx₀⟩
  intro ⟨_, hg_norm⟩
  exact not_lt_of_ge (norm_nonneg _) (lt_of_lt_of_le (hg_norm x₀ hx₀) hδ)

/-- The local $C^0$-ball `PaperLib.Dynamics.c0BallOn` is a convex subset of $X \to E$. -/
theorem convex_c0BallOn [NormedSpace ℝ E] (f : X → E) (S : Set X) (δ : ℝ) :
    Convex ℝ (c0BallOn f S δ) := by
  intro g₀ hg₀ g₁ hg₁ a b ha hb hab
  refine ⟨(continuousOn_const.smul hg₀.1).add (continuousOn_const.smul hg₁.1), fun x hx ↦ ?_⟩
  have hdecomp : (a • g₀ + b • g₁) x - f x = a • (g₀ x - f x) + b • (g₁ x - f x) := by
    calc (a • g₀ + b • g₁) x - f x
      _ = a • g₀ x + b • g₁ x - (a + b) • f x := by rw [hab, one_smul]; rfl
      _ = a • (g₀ x - f x) + b • (g₁ x - f x) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  rw [hdecomp]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simpa using hg₁.2 x hx
  · calc ‖a • (g₀ x - f x) + b • (g₁ x - f x)‖
      _ ≤ ‖a • (g₀ x - f x)‖ + ‖b • (g₁ x - f x)‖ := norm_add_le _ _
      _ = a * ‖g₀ x - f x‖ + b * ‖g₁ x - f x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * δ + b * δ := by
        have h1 : a * ‖g₀ x - f x‖ < a * δ := mul_lt_mul_of_pos_left (hg₀.2 x hx) ha_pos
        have h2 : b * ‖g₁ x - f x‖ ≤ b * δ := mul_le_mul_of_nonneg_left (le_of_lt (hg₁.2 x hx)) hb
        linarith
      _ = δ := by rw [← add_mul, hab, one_mul]

/-- The global $C^0$-ball `PaperLib.Dynamics.c0Ball` is a convex subset of $X \to E$. -/
theorem convex_c0Ball [NormedSpace ℝ E] (f : X → E) (δ : ℝ) : Convex ℝ (c0Ball f δ) := by
  have heq : c0Ball f δ = c0BallOn f univ δ := by
    ext g
    simp only [mem_c0Ball, mem_c0BallOn, mem_univ, forall_true_left, continuousOn_univ]
  rw [heq]
  exact convex_c0BallOn f univ δ

/-- For every $g_0, g_1 \in \mathrm{c0Ball}\ f\ \delta$ and $t \in [0, 1]$, the straight-line
homotopy slice `AffineMap.lineMap` belongs to `PaperLib.Dynamics.c0Ball`. -/
theorem lineMap_mem_c0Ball [NormedSpace ℝ E] {f g₀ g₁ : X → E} {δ t : ℝ}
    (hg₀ : g₀ ∈ c0Ball f δ) (hg₁ : g₁ ∈ c0Ball f δ) (ht : t ∈ Icc 0 1) :
    AffineMap.lineMap g₀ g₁ t ∈ c0Ball f δ :=
  (convex_c0Ball f δ).lineMap_mem hg₀ hg₁ ht

/-- For every $g_0, g_1 \in \mathrm{c0BallOn}\ f\ S\ \delta$ and $t \in [0, 1]$, the straight-line
homotopy slice `AffineMap.lineMap` belongs to `PaperLib.Dynamics.c0BallOn`. -/
theorem lineMap_mem_c0BallOn [NormedSpace ℝ E] {f g₀ g₁ : X → E} {S : Set X} {δ t : ℝ}
    (hg₀ : g₀ ∈ c0BallOn f S δ) (hg₁ : g₁ ∈ c0BallOn f S δ) (ht : t ∈ Icc 0 1) :
    AffineMap.lineMap g₀ g₁ t ∈ c0BallOn f S δ :=
  (convex_c0BallOn f S δ).lineMap_mem hg₀ hg₁ ht

omit [TopologicalSpace X] in
private lemma lineMap_eq_fun [NormedSpace ℝ E] (f g : X → E) :
    (fun p : ℝ × X ↦ AffineMap.lineMap f g p.1 p.2) =
      fun p : ℝ × X ↦ (1 - p.1) • f p.2 + p.1 • g p.2 := by
  ext p
  simp [AffineMap.lineMap_apply_module]

/-- If $f$ and $g$ are continuous on $X$, then $(t, x) \mapsto \mathrm{lineMap}(f, g)(t)(x)$ is
jointly continuous on $\mathbb{R} \times X$. -/
@[fun_prop]
theorem continuous_lineMap [NormedSpace ℝ E] {f g : X → E}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : ℝ × X ↦ AffineMap.lineMap f g p.1 p.2) := by
  rw [lineMap_eq_fun]
  exact ((continuous_const.sub continuous_fst).smul (hf.comp continuous_snd)).add
    (continuous_fst.smul (hg.comp continuous_snd))

/-- If $f$ and $g$ are continuous on $\overline{U}$, then
$(t, x) \mapsto \mathrm{lineMap}(f, g)(t)(x)$ is continuous on $[0, 1] \times \overline{U}$. -/
@[fun_prop]
theorem continuousOn_lineMap [NormedSpace ℝ E] {f g : X → E} {U : Set X}
    (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U)) :
    ContinuousOn (fun p : ℝ × X ↦ AffineMap.lineMap f g p.1 p.2) (Icc 0 1 ×ˢ closure U) := by
  rw [lineMap_eq_fun]
  have hf_snd : ContinuousOn (fun p : ℝ × X ↦ f p.2) (Icc 0 1 ×ˢ closure U) :=
    hf.comp continuousOn_snd fun _ hp ↦ hp.2
  have hg_snd : ContinuousOn (fun p : ℝ × X ↦ g p.2) (Icc 0 1 ×ˢ closure U) :=
    hg.comp continuousOn_snd fun _ hp ↦ hp.2
  exact ((continuousOn_const.sub continuousOn_fst).smul hf_snd).add
    (continuousOn_fst.smul hg_snd)

end C0PerturbationBallsAndLineMap

section UniformIterateC0Stability

open Set Function Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- On a compact set $K \subseteq E$ disjoint from $\mathrm{Fix}(h)$ on which $h : E \to E$ is
continuous, the displacement $\|x - h(x)\|$ is bounded below by a positive constant
$\varepsilon > 0$. -/
theorem exists_pos_le_norm_sub_of_disjoint {h : E → E} {K : Set E}
    (hK : IsCompact K) (hcont : ContinuousOn h K) (hdisj : fixedPoints h ∩ K = ∅) :
    ∃ ε > 0, ∀ x ∈ K, ε ≤ ‖x - h x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim (notMem_empty _ hx)⟩
  · have hnorm_cont : ContinuousOn (fun x : E ↦ ‖x - h x‖) K :=
      (continuousOn_id.sub hcont).norm
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne hnorm_cont
    have hx₀_not_fix : x₀ ∉ fixedPoints h := by
      intro hx₀_fix
      have hmem : x₀ ∈ fixedPoints h ∩ K := ⟨hx₀_fix, hx₀K⟩
      rw [hdisj] at hmem
      exact notMem_empty x₀ hmem
    have hpos : 0 < ‖x₀ - h x₀‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact fun heq ↦ hx₀_not_fix heq.symm
    exact ⟨‖x₀ - h x₀‖, hpos, fun x hx ↦ hx₀_min hx⟩

/-- On a compact set $K \subseteq E$ disjoint from
$\bigcup_{k \in \mathrm{Icc}\ 1\ n} \mathrm{Fix}(f^{[k]})$ on which the iterates $f^{[k]}$
($1 \le k \le n$) are continuous, there exists $\varepsilon > 0$ such that
$\varepsilon \le \|x - f^{[k]}(x)\|$ for all $1 \le k \le n$ and $x \in K$. -/
theorem exists_pos_le_norm_sub_iterate_Icc_of_disjoint {f : E → E} {K : Set E} {n : ℕ}
    (hK : IsCompact K) (hcont : ∀ k ∈ Finset.Icc 1 n, ContinuousOn (f^[k]) K)
    (hdisj : (⋃ k ∈ Finset.Icc 1 n, fixedPoints (f^[k])) ∩ K = ∅) :
    ∃ ε > 0, ∀ k ∈ Finset.Icc 1 n, ∀ x ∈ K, ε ≤ ‖x - f^[k] x‖ := by
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, fun k hk ↦ False.elim (by simp at hk)⟩
  | succ n ih =>
    have hsub_n : (⋃ k ∈ Finset.Icc 1 n, fixedPoints (f^[k])) ⊆
        ⋃ k ∈ Finset.Icc 1 (n + 1), fixedPoints (f^[k]) := by
      refine biUnion_mono ?_ fun _ _ ↦ Subset.rfl
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, le_trans hk.2 (Nat.le_succ n)⟩
    have hdisj_n : (⋃ k ∈ Finset.Icc 1 n, fixedPoints (f^[k])) ∩ K = ∅ := by
      rw [← subset_empty_iff, ← hdisj]
      exact inter_subset_inter_left K hsub_n
    have hcont_n : ∀ k ∈ Finset.Icc 1 n, ContinuousOn (f^[k]) K :=
      fun k hk ↦ hcont k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ n)⟩)
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := ih hcont_n hdisj_n
    have hmem_succ : n + 1 ∈ Finset.Icc 1 (n + 1) := by simp
    have hdisj_succ : fixedPoints (f^[n + 1]) ∩ K = ∅ := by
      rw [← subset_empty_iff, ← hdisj]
      exact inter_subset_inter_left K fun x hx ↦ mem_biUnion hmem_succ hx
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
      exists_pos_le_norm_sub_of_disjoint hK (hcont (n + 1) hmem_succ) hdisj_succ
    refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun k hk x hx ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    rcases Nat.of_le_succ hk.2 with hkn | rfl
    · exact le_trans (min_le_left ε₁ ε₂) (hε₁ k (Finset.mem_Icc.mpr ⟨hk.1, hkn⟩) x hx)
    · exact le_trans (min_le_right ε₁ ε₂) (hε₂ x hx)

/-- In a proper normed space $E$, for any continuous map $f : E \to E$, compact set $K \subseteq E$,
iterate $k \in \mathbb{N}$, and $\varepsilon > 0$, there exist a compact set $B \subseteq E$ and
$\delta > 0$ such that any map $g : E \to E$ satisfying $\|g(y) - f(y)\| < \delta$ for all
$y \in B$ satisfies $\|g^{[k]}(x) - f^{[k]}(x)\| < \varepsilon$ for all $x \in K$. -/
theorem exists_isCompact_and_pos_norm_iterate_sub_lt [ProperSpace E] {f : E → E} {K : Set E}
    (hf : Continuous f) (hK : IsCompact K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set E, IsCompact B ∧ ∃ δ > 0, ∀ g : E → E,
      (∀ y ∈ B, ‖g y - f y‖ < δ) → ∀ x ∈ K, ‖g^[k] x - f^[k] x‖ < ε := by
  induction k generalizing ε with
  | zero =>
    exact ⟨∅, isCompact_empty, 1, zero_lt_one, fun _ _ _ _ ↦ by simpa using hε⟩
  | succ k ih =>
    obtain ⟨R, hR_sub⟩ := (hK.image (hf.iterate k)).isBounded.subset_closedBall (0 : E)
    let B₁ : Set E := closedBall (0 : E) (max R 0 + 1)
    have hB₁_comp : IsCompact B₁ := isCompact_closedBall (0 : E) (max R 0 + 1)
    have hf_uc : UniformContinuousOn f B₁ :=
      hB₁_comp.uniformContinuousOn_of_continuous hf.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hf_uc
    obtain ⟨η, hη_pos, hη⟩ := hf_uc (ε / 2) (half_pos hε)
    obtain ⟨B₀, hB₀_comp, δ₀, hδ₀_pos, hδ₀⟩ := ih (lt_min hη_pos zero_lt_one)
    refine ⟨B₀ ∪ B₁, hB₀_comp.union hB₁_comp, min δ₀ (ε / 2),
      lt_min hδ₀_pos (half_pos hε), fun g hg x hx ↦ ?_⟩
    have hstep := hδ₀ g (fun y hy ↦ lt_of_lt_of_le (hg y (Or.inl hy)) (min_le_left _ _)) x hx
    have hmemR : f^[k] x ∈ closedBall (0 : E) R := hR_sub (mem_image_of_mem (f^[k]) hx)
    rw [mem_closedBall_zero_iff] at hmemR
    have hfk_mem : f^[k] x ∈ B₁ := mem_closedBall_zero_iff.mpr (by linarith [le_max_left R 0])
    have hgk_mem : g^[k] x ∈ B₁ := by
      rw [mem_closedBall_zero_iff]
      have hdiff : ‖g^[k] x - f^[k] x‖ < 1 := lt_of_lt_of_le hstep (min_le_right η 1)
      linarith [norm_le_insert' (g^[k] x) (f^[k] x), le_max_left R 0]
    have hf_step : ‖f (g^[k] x) - f (f^[k] x)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hη (g^[k] x) hgk_mem (f^[k] x) hfk_mem
        (by rw [dist_eq_norm]; exact lt_of_lt_of_le hstep (min_le_left η 1))
    have hg_step : ‖g (g^[k] x) - f (g^[k] x)‖ < ε / 2 :=
      lt_of_lt_of_le (hg (g^[k] x) (Or.inr hgk_mem)) (min_le_right δ₀ (ε / 2))
    rw [iterate_succ_apply', iterate_succ_apply']
    calc ‖g (g^[k] x) - f (f^[k] x)‖
      _ = ‖(g (g^[k] x) - f (g^[k] x)) + (f (g^[k] x) - f (f^[k] x))‖ := by abel_nf
      _ ≤ ‖g (g^[k] x) - f (g^[k] x)‖ + ‖f (g^[k] x) - f (f^[k] x)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hg_step hf_step
      _ = ε := add_halves ε

/-- In a proper normed space $E$, for any continuous map $f : E \to E$, compact set
$K \subseteq E$, iterate $k \in \mathbb{N}$, and $\varepsilon > 0$, there exists $\delta > 0$ such
that any map $g : E \to E$ satisfying $\|g(y) - f(y)\| < \delta$ for all $y \in E$ satisfies
$\|g^{[k]}(x) - f^{[k]}(x)\| < \varepsilon$ for all $x \in K$. -/
theorem exists_pos_norm_iterate_sub_lt [ProperSpace E] {f : E → E} {K : Set E}
    (hf : Continuous f) (hK : IsCompact K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : E → E, (∀ y, ‖g y - f y‖ < δ) → ∀ x ∈ K, ‖g^[k] x - f^[k] x‖ < ε := by
  obtain ⟨B, _, δ, hδ_pos, hδ⟩ := exists_isCompact_and_pos_norm_iterate_sub_lt hf hK k hε
  exact ⟨δ, hδ_pos, fun g hg ↦ hδ g fun y _ ↦ hg y⟩

/-- In a proper normed space $E$, for any continuous map $f : E \to E$, compact set $K \subseteq E$,
bound $n \in \mathbb{N}$, and $\varepsilon > 0$, there exist a compact set $B \subseteq E$ and
$\delta > 0$ such that any map $g : E \to E$ satisfying $\|g(y) - f(y)\| < \delta$ for all
$y \in B$ satisfies $\|g^{[k]}(x) - f^{[k]}(x)\| < \varepsilon$ for all $1 \le k \le n$ and
$x \in K$. -/
theorem exists_isCompact_and_pos_forall_Icc_norm_iterate_sub_lt [ProperSpace E] {f : E → E}
    {K : Set E} (hf : Continuous f) (hK : IsCompact K) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set E, IsCompact B ∧ ∃ δ > 0, ∀ g : E → E,
      (∀ y ∈ B, ‖g y - f y‖ < δ) →
        ∀ k ∈ Finset.Icc 1 n, ∀ x ∈ K, ‖g^[k] x - f^[k] x‖ < ε := by
  induction n with
  | zero =>
    exact ⟨∅, isCompact_empty, 1, zero_lt_one, fun _ _ k hk ↦ False.elim (by simp at hk)⟩
  | succ n ih =>
    obtain ⟨B₁, hB₁, δ₁, hδ₁_pos, hδ₁⟩ := ih
    obtain ⟨B₂, hB₂, δ₂, hδ₂_pos, hδ₂⟩ :=
      exists_isCompact_and_pos_norm_iterate_sub_lt hf hK (n + 1) hε
    refine ⟨B₁ ∪ B₂, hB₁.union hB₂, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun g hg k hk x hx ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    rcases Nat.of_le_succ hk.2 with hkn | rfl
    · exact hδ₁ g (fun y hy ↦ lt_of_lt_of_le (hg y (Or.inl hy)) (min_le_left δ₁ δ₂))
        k (Finset.mem_Icc.mpr ⟨hk.1, hkn⟩) x hx
    · exact hδ₂ g (fun y hy ↦ lt_of_lt_of_le (hg y (Or.inr hy)) (min_le_right δ₁ δ₂)) x hx

/-- In a proper normed space $E$, for any continuous map $f : E \to E$, compact set
$K \subseteq E$, bound $n \in \mathbb{N}$, and $\varepsilon > 0$, there exists $\delta > 0$ such
that any map $g : E \to E$ satisfying $\|g(y) - f(y)\| < \delta$ for all $y \in E$ satisfies
$\|g^{[k]}(x) - f^{[k]}(x)\| < \varepsilon$ for all $1 \le k \le n$ and $x \in K$. -/
theorem exists_pos_forall_Icc_norm_iterate_sub_lt [ProperSpace E] {f : E → E} {K : Set E}
    (hf : Continuous f) (hK : IsCompact K) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : E → E, (∀ y, ‖g y - f y‖ < δ) →
      ∀ k ∈ Finset.Icc 1 n, ∀ x ∈ K, ‖g^[k] x - f^[k] x‖ < ε := by
  obtain ⟨B, _, δ, hδ_pos, hδ⟩ :=
    exists_isCompact_and_pos_forall_Icc_norm_iterate_sub_lt hf hK n hε
  exact ⟨δ, hδ_pos, fun g hg ↦ hδ g fun y _ ↦ hg y⟩

/-- If $\|g^{[k]}(x) - f^{[k]}(x)\| < \|x - f^{[k]}(x)\|$ for all $1 \le k \le n$ and
$x \in \overline{U} \setminus V$, then
$(\bigcup_{k \in \mathrm{Icc}\ 1\ n} \mathrm{Fix}(g^{[k]})) \cap \overline{U} \subseteq V$. -/
theorem biUnion_fixedPoints_iterate_inter_closure_subset_of_norm_iterate_sub_lt {f g : E → E}
    {U V : Set E} {n : ℕ}
    (hlt : ∀ k ∈ Finset.Icc 1 n, ∀ x ∈ closure U \ V, ‖g^[k] x - f^[k] x‖ < ‖x - f^[k] x‖) :
    (⋃ k ∈ Finset.Icc 1 n, fixedPoints (g^[k])) ∩ closure U ⊆ V := by
  rintro x ⟨hxPer, hxU⟩
  by_contra hxV
  rcases mem_iUnion₂.mp hxPer with ⟨k, hk, hgkx⟩
  have hlt_x := hlt k hk x ⟨hxU, hxV⟩
  have heq : g^[k] x = x := hgkx
  rw [heq] at hlt_x
  exact lt_irrefl _ hlt_x

/-- In a proper normed space $E$, if $\overline{U}$ is compact, $V \subseteq E$ is open,
$f : E \to E$ is continuous, and
$(\bigcup_{k \in \mathrm{Icc}\ 1\ n} \mathrm{Fix}(f^{[k]})) \cap \overline{U} \subseteq V$, then
there exist a compact set $B \subseteq E$ and $\delta > 0$ such that every
$g \in \mathrm{c0BallOn}\ f\ B\ \delta$ satisfies
$(\bigcup_{k \in \mathrm{Icc}\ 1\ n} \mathrm{Fix}(g^{[k]})) \cap \overline{U} \subseteq V$. -/
theorem exists_isCompact_c0BallOn_biUnion_fixedPoints_iterate_subset [ProperSpace E] {f : E → E}
    {U V : Set E} {n : ℕ} (hf_cont : Continuous f) (hU_comp : IsCompact (closure U))
    (hV : IsOpen V) (hPer : (⋃ k ∈ Finset.Icc 1 n, fixedPoints (f^[k])) ∩ closure U ⊆ V) :
    ∃ B : Set E, IsCompact B ∧ ∃ δ > 0, ∀ g ∈ c0BallOn f B δ,
      (⋃ k ∈ Finset.Icc 1 n, fixedPoints (g^[k])) ∩ closure U ⊆ V := by
  have hK_comp : IsCompact (closure U \ V) := hU_comp.diff hV
  have hK_disj : (⋃ k ∈ Finset.Icc 1 n, fixedPoints (f^[k])) ∩ (closure U \ V) = ∅ := by
    rw [← subset_empty_iff]
    rintro x ⟨hxPer, hxU, hxV⟩
    exact hxV (hPer ⟨hxPer, hxU⟩)
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_le_norm_sub_iterate_Icc_of_disjoint hK_comp
    (fun k _ ↦ (hf_cont.iterate k).continuousOn) hK_disj
  obtain ⟨B, hB_comp, δ, hδ_pos, hδ⟩ :=
    exists_isCompact_and_pos_forall_Icc_norm_iterate_sub_lt hf_cont hU_comp n hε_pos
  refine ⟨B, hB_comp, δ, hδ_pos, fun g hg ↦ ?_⟩
  refine biUnion_fixedPoints_iterate_inter_closure_subset_of_norm_iterate_sub_lt (f := f)
    fun k hk x hx ↦ ?_
  exact lt_of_lt_of_le (hδ g hg.2 k hk x hx.1) (hε k hk x hx)

/-- In a proper normed space $E$, if $\overline{U}$ is compact, $V \subseteq E$ is open,
$f : E \to E$ is continuous, and
$(\bigcup_{k \in \mathrm{Icc}\ 1\ n} \mathrm{Fix}(f^{[k]})) \cap \overline{U} \subseteq V$, then
there exists $\delta > 0$ such that every $g \in \mathrm{c0Ball}\ f\ \delta$ satisfies
$(\bigcup_{k \in \mathrm{Icc}\ 1\ n} \mathrm{Fix}(g^{[k]})) \cap \overline{U} \subseteq V$. -/
theorem exists_c0Ball_biUnion_fixedPoints_iterate_subset [ProperSpace E] {f : E → E}
    {U V : Set E} {n : ℕ} (hf_cont : Continuous f) (hU_comp : IsCompact (closure U))
    (hV : IsOpen V) (hPer : (⋃ k ∈ Finset.Icc 1 n, fixedPoints (f^[k])) ∩ closure U ⊆ V) :
    ∃ δ > 0, ∀ g ∈ c0Ball f δ,
      (⋃ k ∈ Finset.Icc 1 n, fixedPoints (g^[k])) ∩ closure U ⊆ V := by
  obtain ⟨B, _, δ, hδ_pos, hδ⟩ :=
    exists_isCompact_c0BallOn_biUnion_fixedPoints_iterate_subset hf_cont hU_comp hV hPer
  exact ⟨δ, hδ_pos, fun g hg ↦ hδ g (c0Ball_subset_c0BallOn f B δ hg)⟩

/-- Local level-$1$ perturbation containment on `PaperLib.Dynamics.c0BallOn`: if $\overline{U}$ is
compact, $V \subseteq E$ is open, $f$ is continuous on $\overline{U}$, and
$\mathrm{Fix}(f) \cap \overline{U} \subseteq V$, then there exists $\delta > 0$ such that every
$g \in \mathrm{c0BallOn}\ f\ (\mathrm{closure}\ U)\ \delta$ satisfies
$\mathrm{Fix}(g) \cap \overline{U} \subseteq V$. -/
theorem exists_c0BallOn_fixedPoints_subset_of_isCompact {f : E → E} {U V : Set E}
    (hf : ContinuousOn f (closure U)) (hU_comp : IsCompact (closure U)) (hV : IsOpen V)
    (hFix : fixedPoints f ∩ closure U ⊆ V) :
    ∃ δ > 0, ∀ g ∈ c0BallOn f (closure U) δ, fixedPoints g ∩ closure U ⊆ V := by
  have hK_comp : IsCompact (closure U \ V) := hU_comp.diff hV
  have hK_disj : fixedPoints f ∩ (closure U \ V) = ∅ := by
    rw [← subset_empty_iff]
    rintro x ⟨hxFix, hxU, hxV⟩
    exact hxV (hFix ⟨hxFix, hxU⟩)
  obtain ⟨ε, hε_pos, hε⟩ :=
    exists_pos_le_norm_sub_of_disjoint hK_comp (hf.mono sdiff_subset) hK_disj
  refine ⟨ε, hε_pos, fun g hg x ⟨hxFix, hxU⟩ ↦ ?_⟩
  by_contra hxV
  have hle : ε ≤ ‖x - f x‖ := hε x ⟨hxU, hxV⟩
  have hlt : ‖g x - f x‖ < ε := hg.2 x hxU
  have heq : g x = x := hxFix
  rw [heq] at hlt
  exact not_lt_of_ge hle hlt

/-- On any preordered type $\alpha$, if $f(x) < x$ for all $x \in \alpha$, then $f^{[k]}(x) < x$
for every $k \ge 1$ and $x \in \alpha$. -/
theorem iterate_lt_self_of_forall_lt {α : Type*} [Preorder α] {f : α → α}
    (hlt : ∀ x, f x < x) {k : ℕ} (hk : 1 ≤ k) (x : α) :
    f^[k] x < x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing x with
  | zero => exact hlt x
  | succ m ih =>
    rw [iterate_succ_apply]
    exact lt_trans (ih (f x)) (hlt x)

/-- On any preordered type $\alpha$, if $f(x) < x$ for all $x \in \alpha$, then
$\mathrm{Fix}(f^{[k]}) = \emptyset$ for every $k \ge 1$. -/
theorem fixedPoints_iterate_eq_empty_of_forall_lt {α : Type*} [Preorder α] {f : α → α}
    (hlt : ∀ x, f x < x) {k : ℕ} (hk : 1 ≤ k) :
    fixedPoints (f^[k]) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun x hx ↦ ne_of_lt (iterate_lt_self_of_forall_lt hlt hk x) hx

/-- On any preordered type $\alpha$, if $f(x) < x$ for all $x \in \alpha$, then $\mathrm{Per}(f) =
\emptyset$. -/
theorem periodicPts_eq_empty_of_forall_lt {α : Type*} [Preorder α] {f : α → α}
    (hlt : ∀ x, f x < x) :
    periodicPts f = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨k, hk, hkx⟩
  have hmem : x ∈ fixedPoints (f^[k]) := hkx
  rw [fixedPoints_iterate_eq_empty_of_forall_lt hlt hk] at hmem
  exact notMem_empty x hmem

/-- The 1D shift map $f(x) = x - (1 + x^2)^{-1}$ on $\mathbb{R}$, used as a counterexample to
unbounded $C^0$-perturbation stability without compact closure. -/
noncomputable def unboundedShiftMap (x : ℝ) : ℝ :=
  x - 1 / (1 + x ^ 2)

/-- Pointwise evaluation of `PaperLib.Dynamics.unboundedShiftMap`. -/
@[grind =]
theorem unboundedShiftMap_apply (x : ℝ) :
    unboundedShiftMap x = x - 1 / (1 + x ^ 2) := by
  unfold unboundedShiftMap
  rfl

/-- The map `PaperLib.Dynamics.unboundedShiftMap` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_unboundedShiftMap : Continuous unboundedShiftMap :=
  continuous_id.sub (continuous_const.div (continuous_const.add (continuous_pow 2))
    fun x ↦ by positivity)

/-- For every $x \in \mathbb{R}$, $x - (1 + x^2)^{-1} < x$. -/
theorem unboundedShiftMap_lt_self (x : ℝ) : unboundedShiftMap x < x := by
  rw [unboundedShiftMap_apply]
  have hpos : 0 < 1 / (1 + x ^ 2) := by positivity
  linarith

/-- For every $k \ge 1$ and $x \in \mathbb{R}$, $f^{[k]}(x) < x$. -/
theorem iterate_unboundedShiftMap_lt_self {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    unboundedShiftMap^[k] x < x :=
  iterate_lt_self_of_forall_lt unboundedShiftMap_lt_self hk x

/-- The map `PaperLib.Dynamics.unboundedShiftMap` has no periodic points of any period
$k \ge 1$. -/
@[simp]
theorem fixedPoints_iterate_unboundedShiftMap {k : ℕ} (hk : 1 ≤ k) :
    fixedPoints (unboundedShiftMap^[k]) = ∅ :=
  fixedPoints_iterate_eq_empty_of_forall_lt unboundedShiftMap_lt_self hk

/-- The map `PaperLib.Dynamics.unboundedShiftMap` has no fixed points on $\mathbb{R}$. -/
@[simp]
theorem fixedPoints_unboundedShiftMap : fixedPoints unboundedShiftMap = ∅ :=
  fixedPoints_iterate_unboundedShiftMap le_rfl

/-- The map `PaperLib.Dynamics.unboundedShiftMap` has no periodic points on $\mathbb{R}$. -/
@[simp]
theorem periodicPts_unboundedShiftMap : periodicPts unboundedShiftMap = ∅ :=
  periodicPts_eq_empty_of_forall_lt unboundedShiftMap_lt_self

/-- Counterexample to global $C^0$-perturbation fixed-point containment on the unbounded domain
$U = \mathbb{R}$: although $\mathrm{Fix}(\mathrm{unboundedShiftMap}) = \emptyset$, for every
$\delta > 0$ there exists a continuous map $g \in \mathrm{c0Ball}\ \mathrm{unboundedShiftMap}\
\delta$ having a fixed point $x_0 \in \mathrm{Fix}(g)$. -/
theorem exists_fixedPoint_unboundedShiftMap_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ c0Ball unboundedShiftMap δ, (fixedPoints g).Nonempty := by
  let c : ℝ := min (δ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (half_pos hδ) (by norm_num)
  have hc_le_half : c ≤ 1 / 2 := min_le_right (δ / 2) (1 / 2)
  have hc_lt_δ : c < δ := lt_of_le_of_lt (min_le_left (δ / 2) (1 / 2)) (half_lt_self hδ)
  let g : ℝ → ℝ := fun x ↦ unboundedShiftMap x + c
  refine ⟨g, ⟨continuous_unboundedShiftMap.add continuous_const, fun x ↦ ?_⟩, ?_⟩
  · have hsub : g x - unboundedShiftMap x = c := add_sub_cancel_left (unboundedShiftMap x) c
    rw [hsub, Real.norm_of_nonneg (le_of_lt hc_pos)]
    exact hc_lt_δ
  · let x₀ : ℝ := Real.sqrt (1 / c - 1)
    refine ⟨x₀, ?_⟩
    have h1c : 1 ≤ 1 / c := by
      rw [le_div_iff₀ hc_pos]
      linarith
    have hsq : x₀ ^ 2 = 1 / c - 1 := Real.sq_sqrt (by linarith)
    have hdenom : 1 + x₀ ^ 2 = 1 / c := by linarith
    simp only [mem_fixedPoints, IsFixedPt, g, unboundedShiftMap_apply]
    rw [hdenom, one_div_one_div]
    ring

end UniformIterateC0Stability

end PaperLib.Dynamics
