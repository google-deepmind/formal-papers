/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import PaperLib.Analysis.CalculusOfVariations.SymmetricMountainPass
public import PaperLib.Analysis.Variational.Ekeland

import PaperLib.Analysis.CalculusOfVariations.BorsukGenus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Bartsch's Fountain Theorem

This module proves Bartsch's Fountain Theorem (Willem, *Minimax Theorems*) for even $C^1$
functionals on real Banach spaces under standard Lean axioms, using a deformation-free Ekeland
variational principle and symmetrized partition-of-unity tent pseudogradients rather than
Banach-space ordinary differential equation flows.

## Main declarations

- `PaperLib.CalculusOfVariations.exists_mem_sphere_inter_of_mem_oddBoundaryMapSpace`: every odd
  continuous map `γ ∈ TauCeti.oddBoundaryMapSpace Y r₂` intersects the sphere of radius
  `r₁ ∈ (0, r₂)` inside any closed complement `Z` of a finite-dimensional subspace `E₁` with
  `finrank E₁ < finrank Y`.
- `PaperLib.CalculusOfVariations.fountainMinimaxLevel`: the Bartsch minimax value
  `c(φ, Y, R) = inf_{γ ∈ oddBoundaryMapSpace Y R} sup_{x ∈ closedBall 0 R} φ (γ x)`, together with
  its definitional and `⨅`/`⨆` characterizations, constant evaluation, and monotonicity APIs.
- `PaperLib.CalculusOfVariations.exists_approx_critical_point_fountainMinimaxLevel`,
  `PaperLib.CalculusOfVariations.exists_isPalaisSmaleSeqAt_fountainMinimaxLevel`,
  `PaperLib.CalculusOfVariations.exists_critical_of_bartsch_level`: quantitative Ekeland minimax
  theorem, Palais--Smale sequence existence, and single-level critical point theorem at
  `fountainMinimaxLevel φ Y r₂`.
- `PaperLib.CalculusOfVariations.bartsch_fountain_of_isPalaisSmaleAt_pos`,
  `PaperLib.CalculusOfVariations.bartsch_fountain`,
  `PaperLib.CalculusOfVariations.bartsch_fountain_of_bddAbove_ball`: Bartsch's Fountain Theorem
  under levelwise positive Palais--Smale, global Palais--Smale, and complemented-index splittings
  `E = Y n ⊕ Z n` when `φ` is bounded above on bounded sets.
- `PaperLib.CalculusOfVariations.exists_bartsch_fountain_witness_l2`,
  `PaperLib.CalculusOfVariations.not_bartsch_fountain_without_even`,
  `PaperLib.CalculusOfVariations.not_exists_critical_of_bartsch_level_of_finrank_eq`:
  infinite-dimensional non-vacuity witness on `ℓ²(ℕ, ℝ)` satisfying global Palais--Smale and all
  geometric hypotheses, and finite-dimensional sharpness counterexamples showing that neither
  evenness nor the strict dimension inequality `finrank E₁ < finrank Y` can be dropped.

## References

* T. Bartsch, *Infinitely many solutions of a symmetric Dirichlet problem*, Nonlinear Analysis
  **20** (1993), 1205--1216.
* T. Bartsch, *Topological Methods for Variational Problems with Symmetries*, Lecture Notes in
  Mathematics **1560**, Springer, 1993.
* M. Willem, *Minimax Theorems*, Progress in Nonlinear Differential Equations and Their
  Applications **24**, Birkhäuser, 1996.
* I. Bailleul, H. Eulry, T. Robert, *Variational methods for some singular stochastic elliptic
  PDEs*, arXiv:2202.09628 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Module Set Topology

namespace PaperLib.CalculusOfVariations

open PaperLib.Analysis.CalculusOfVariations

/-! ### Odd-map sphere intersection lemma -/

section OddSphereIntersection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a continuous map on `closedBall (0 : Y) R` by `0` outside the closed ball so that
Krasnoselskii genus inequalities apply on subsets of `Y`. -/
private noncomputable def closedBallOddExt {Y : Submodule ℝ E} {R : ℝ}
    (γ : C(closedBall (0 : Y) R, E)) (v : Y) : E := by
  classical exact if hv : v ∈ closedBall (0 : Y) R then γ ⟨v, hv⟩ else 0

private lemma closedBallOddExt_apply {Y : Submodule ℝ E} {R : ℝ}
    (γ : C(closedBall (0 : Y) R, E)) {v : Y} (hv : v ∈ closedBall (0 : Y) R) :
    closedBallOddExt γ v = γ ⟨v, hv⟩ := by
  classical simp only [closedBallOddExt, dite_eq_left_of_eq_true (eq_true hv)]

private lemma continuousOn_closedBallOddExt {Y : Submodule ℝ E} {R : ℝ}
    (γ : C(closedBall (0 : Y) R, E)) {S : Set Y} (hS : S ⊆ closedBall (0 : Y) R) :
    ContinuousOn (closedBallOddExt γ) S := by
  rw [Metric.continuousOn_iff]; intro v hv ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp γ.continuous ⟨v, hS hv⟩ ε hε
  exact ⟨δ, hδ_pos, fun w hw hdist ↦ by
    rw [closedBallOddExt_apply γ (hS hv), closedBallOddExt_apply γ (hS hw)]
    exact hδ ⟨w, hS hw⟩ hdist⟩

private lemma closedBallOddExt_neg {Y : Submodule ℝ E} {R : ℝ}
    {γ : C(closedBall (0 : Y) R, E)} (hγ : γ ∈ TauCeti.oddBoundaryMapSpace Y R)
    {v : Y} (hv : v ∈ closedBall (0 : Y) R) :
    closedBallOddExt γ (-v) = -closedBallOddExt γ v := by
  have hnv : -v ∈ closedBall (0 : Y) R := by simpa only [mem_closedBall_zero_iff, norm_neg] using hv
  rw [closedBallOddExt_apply γ hv, closedBallOddExt_apply γ hnv]; exact hγ.1 ⟨v, hv⟩

/-- **Bartsch odd-map sphere intersection lemma.**
Let `Y, E₁, Z` be subspaces of a real normed space `E` with `Y` and `E₁` finite-dimensional,
`E₁ ⊕ Z = E`, `Z` closed, and `Module.finrank ℝ E₁ < Module.finrank ℝ Y`. For any radii
`0 < r₁ < r₂` and every odd continuous map `γ ∈ TauCeti.oddBoundaryMapSpace Y r₂`, there exists
`x ∈ closedBall (0 : Y) r₂` such that `γ x ∈ Z` and `‖γ x‖ = r₁`. -/
theorem exists_mem_sphere_inter_of_mem_oddBoundaryMapSpace
    {Y E₁ Z : Submodule ℝ E} [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E₁]
    (hcompl : IsCompl E₁ Z) (hZ : IsClosed (Z : Set E))
    (hdim : Module.finrank ℝ E₁ < Module.finrank ℝ Y)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {γ : C(closedBall (0 : Y) r₂, E)} (hγ : γ ∈ TauCeti.oddBoundaryMapSpace Y r₂) :
    ∃ x : closedBall (0 : Y) r₂, γ x ∈ Z ∧ ‖γ x‖ = r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  let U : Set Y := {v : Y | ∃ hv : v ∈ closedBall (0 : Y) r₂, ‖γ ⟨v, hv⟩‖ < r₁}
  have hU_sub_ball : U ⊆ ball (0 : Y) r₂ := by
    rintro v ⟨hv, hlt⟩; rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) fun heq ↦ ?_
    have hbdry : ‖γ ⟨v, hv⟩‖ = ‖v‖ := by rw [hγ.2 ⟨v, hv⟩ heq]; rfl
    rw [hbdry, heq] at hlt; exact hr₁₂.not_gt hlt
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]; rintro v ⟨hv_cb, hv_lt⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ :=
      Metric.isOpen_iff.mp isOpen_ball v (hU_sub_ball ⟨hv_cb, hv_lt⟩)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
      (γ.continuous.norm.continuousAt.eventually (gt_mem_nhds hv_lt))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hw ↦ ?_⟩
    have hw_cb : w ∈ closedBall (0 : Y) r₂ :=
      ball_subset_closedBall (hδ₁_ball (Metric.ball_subset_ball (min_le_left _ _) hw))
    exact ⟨hw_cb, hδ₂ (y := ⟨w, hw_cb⟩) ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))⟩
  have hU_symm : IsSymmetric U := by
    rintro v ⟨hv, hlt⟩
    have hnv : -v ∈ closedBall (0 : Y) r₂ := by
      simpa only [mem_closedBall_zero_iff, norm_neg] using hv
    refine ⟨hnv, ?_⟩
    change ‖γ (TauCeti.negClosedBall Y r₂ ⟨v, hv⟩)‖ < r₁; rwa [hγ.1 ⟨v, hv⟩, norm_neg]
  have h0U : (0 : Y) ∈ U := ⟨mem_closedBall_self hr₂.le, by
    rw [TauCeti.map_zero_of_mem_oddBoundaryMapSpace hr₂.le hγ, norm_zero]; exact hr₁⟩
  have hfr_sub_cb : frontier U ⊆ closedBall (0 : Y) r₂ :=
    frontier_subset_closure.trans ((closure_mono hU_sub_ball).trans closure_ball_subset_closedBall)
  have hfr_norm : ∀ v (hv : v ∈ frontier U), ‖γ ⟨v, hfr_sub_cb hv⟩‖ = r₁ := fun v hv ↦ by
    have hv_cb := hfr_sub_cb hv
    have hnotU : v ∉ U := by simpa only [hU_open.interior_eq] using hv.2
    refine le_antisymm ?_ (by by_contra hlt; exact hnotU ⟨hv_cb, not_le.mp hlt⟩)
    by_contra hgt; have hgt' : r₁ < ‖γ ⟨v, hv_cb⟩‖ := not_le.mp hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (γ.continuous.norm.continuousAt.eventually (lt_mem_nhds hgt'))
    obtain ⟨w, ⟨hw_cb, hw_lt⟩, hw_dist⟩ := Metric.mem_closure_iff.mp hv.1 δ hδ_pos
    linarith [hδ (y := ⟨w, hw_cb⟩) (by rwa [dist_comm])]
  have hgen_img : (Module.finrank ℝ E₁ : ℕ∞) <
      krasnoselskiiGenus (closedBallOddExt γ '' frontier U) :=
    (Nat.cast_lt.mpr hdim).trans_le <|
      (finrank_le_krasnoselskiiGenus_frontier hU_open (isBounded_ball.subset hU_sub_ball)
        hU_symm h0U).trans <| krasnoselskiiGenus_le_image
          (continuousOn_closedBallOddExt γ hfr_sub_cb)
          fun v hv ↦ closedBallOddExt_neg hγ (hfr_sub_cb hv)
  obtain ⟨y, ⟨v, hv, rfl⟩, hyZ⟩ :=
    TauCeti.exists_mem_of_finrank_lt_krasnoselskiiGenus hcompl hZ hgen_img
  exact ⟨⟨v, hfr_sub_cb hv⟩, closedBallOddExt_apply γ (hfr_sub_cb hv) ▸ hyZ, hfr_norm v hv⟩

end OddSphereIntersection

/-! ### Bartsch fountain minimax level and API -/

section FountainMinimaxLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Bartsch fountain minimax level** associated to a functional `φ : E → ℝ`, a subspace
`Y : Submodule ℝ E`, and a radius `R : ℝ`:
`inf_{γ ∈ TauCeti.oddBoundaryMapSpace Y R} sup_{x ∈ closedBall (0 : Y) R} φ (γ x)`. -/
noncomputable def fountainMinimaxLevel (φ : E → ℝ) (Y : Submodule ℝ E) (R : ℝ) : ℝ :=
  sInf (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R)

/-- Definitional equality for `PaperLib.CalculusOfVariations.fountainMinimaxLevel`. -/
theorem fountainMinimaxLevel_def (φ : E → ℝ) (Y : Submodule ℝ E) (R : ℝ) :
    fountainMinimaxLevel φ Y R =
      sInf (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R) := by rfl

/-- Characterization of `PaperLib.CalculusOfVariations.fountainMinimaxLevel` as an indexed infimum
of pathwise suprema over `TauCeti.oddBoundaryMapSpace Y R`. -/
theorem fountainMinimaxLevel_eq_iInf_iSup (φ : E → ℝ) (Y : Submodule ℝ E) (R : ℝ) :
    fountainMinimaxLevel φ Y R =
      ⨅ γ : {γ : C(closedBall (0 : Y) R, E) // γ ∈ TauCeti.oddBoundaryMapSpace Y R},
        ⨆ x : closedBall (0 : Y) R, φ (γ.val x) := by
  rw [fountainMinimaxLevel_def, iInf]; congr 1; ext t
  simp only [Set.mem_image, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, h ▸ (TauCeti.pathSupremum_def φ γ).symm⟩,
    fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, h ▸ TauCeti.pathSupremum_def φ γ⟩⟩

private lemma fountainMinimaxLevel_eq_of_forall {φ : E → ℝ} {Y : Submodule ℝ E} {R c : ℝ}
    (h : ∀ γ ∈ TauCeti.oddBoundaryMapSpace Y R, TauCeti.pathSupremum φ γ = c) :
    fountainMinimaxLevel φ Y R = c := by
  have himg : TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R = {c} := by
    ext t; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨γ, hγ, h'⟩ ↦ h' ▸ h γ hγ, fun ht ↦ ⟨TauCeti.closedBallInclusion Y R,
      TauCeti.self_mem_oddBoundaryMapSpace Y R,
      (h _ (TauCeti.self_mem_oddBoundaryMapSpace Y R)).trans ht.symm⟩⟩
  rw [fountainMinimaxLevel_def, himg, csInf_singleton]

/-- For any `R ≥ 0`, the Bartsch fountain minimax level of a constant functional equals the
constant. -/
@[simp] theorem fountainMinimaxLevel_const (Y : Submodule ℝ E) {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    fountainMinimaxLevel (fun _ ↦ c) Y R = c :=
  fountainMinimaxLevel_eq_of_forall fun γ _ ↦ by
    have : Nonempty (closedBall (0 : Y) R) := ⟨⟨0, mem_closedBall_self hR⟩⟩
    rw [TauCeti.pathSupremum_def,
      show Set.range ((fun _ : E ↦ c) ∘ γ) = {c} by ext y; simp [Set.mem_range, eq_comm],
      csSup_singleton]

/-- At radius `0`, `PaperLib.CalculusOfVariations.fountainMinimaxLevel φ Y 0` collapses to `φ 0`.
-/
@[simp, grind =] theorem fountainMinimaxLevel_zero (φ : E → ℝ) (Y : Submodule ℝ E) :
    fountainMinimaxLevel φ Y 0 = φ 0 :=
  fountainMinimaxLevel_eq_of_forall fun γ hγ ↦ by
    have hrng : Set.range (φ ∘ γ) = {φ 0} := by
      ext y; simp only [Set.mem_range, Function.comp_apply, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨⟨0, mem_closedBall_self le_rfl⟩, ?_⟩⟩
      · have hx0 : x = ⟨0, mem_closedBall_self le_rfl⟩ :=
          Subtype.ext (norm_le_zero_iff.mp (mem_closedBall_zero_iff.mp x.property))
        rw [← hx, hx0, TauCeti.map_zero_of_mem_oddBoundaryMapSpace le_rfl hγ]
      · rw [TauCeti.map_zero_of_mem_oddBoundaryMapSpace le_rfl hγ, hy]
    rw [TauCeti.pathSupremum_def, hrng, csSup_singleton]

/-- Under `BddBelow`, `fountainMinimaxLevel φ Y R ≤ pathSupremum φ γ` for every admissible `γ`. -/
theorem fountainMinimaxLevel_le_pathSupremum {φ : E → ℝ} {Y : Submodule ℝ E} {R : ℝ}
    (hbdd : BddBelow (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R))
    {γ : C(closedBall (0 : Y) R, E)} (hγ : γ ∈ TauCeti.oddBoundaryMapSpace Y R) :
    fountainMinimaxLevel φ Y R ≤ TauCeti.pathSupremum φ γ :=
  csInf_le hbdd (mem_image_of_mem (TauCeti.pathSupremum φ) hγ)

/-- Any uniform lower bound on `TauCeti.pathSupremum φ γ` over `TauCeti.oddBoundaryMapSpace Y R`
bounds `PaperLib.CalculusOfVariations.fountainMinimaxLevel φ Y R` from below. -/
theorem le_fountainMinimaxLevel {φ : E → ℝ} {Y : Submodule ℝ E} {R M : ℝ}
    (hM : ∀ γ ∈ TauCeti.oddBoundaryMapSpace Y R, M ≤ TauCeti.pathSupremum φ γ) :
    M ≤ fountainMinimaxLevel φ Y R :=
  le_csInf ((TauCeti.nonempty_oddBoundaryMapSpace Y R).image (TauCeti.pathSupremum φ)) <| by
    rintro _ ⟨γ, hγ, rfl⟩; exact hM γ hγ

/-- Under `BddBelow`, `M ≤ fountainMinimaxLevel φ Y R` iff `M ≤ pathSupremum φ γ` for all
admissible `γ`. -/
theorem le_fountainMinimaxLevel_iff {φ : E → ℝ} {Y : Submodule ℝ E} {R M : ℝ}
    (hbdd : BddBelow (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R)) :
    M ≤ fountainMinimaxLevel φ Y R ↔
      ∀ γ ∈ TauCeti.oddBoundaryMapSpace Y R, M ≤ TauCeti.pathSupremum φ γ :=
  ⟨fun h _ hγ ↦ h.trans (fountainMinimaxLevel_le_pathSupremum hbdd hγ), le_fountainMinimaxLevel⟩

/-- Evaluating at the canonical ball inclusion upper-bounds `fountainMinimaxLevel φ Y R`. -/
theorem fountainMinimaxLevel_le_pathSupremum_inclusion {φ : E → ℝ} {Y : Submodule ℝ E} {R : ℝ}
    (hbdd : BddBelow (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R)) :
    fountainMinimaxLevel φ Y R ≤ TauCeti.pathSupremum φ (TauCeti.closedBallInclusion Y R) :=
  fountainMinimaxLevel_le_pathSupremum hbdd (TauCeti.self_mem_oddBoundaryMapSpace Y R)

/-- Under the Bartsch geometric intersection hypotheses and a lower bound `b ≤ φ u` on
`Z ∩ sphere 0 r₁`, the admissible path suprema are bounded below by `b` and
`b ≤ fountainMinimaxLevel φ Y r₂`. -/
theorem bddBelow_pathSupremum_oddBoundaryMapSpace_of_sphere_lower_bound
    {φ : E → ℝ} (hφ : Continuous φ)
    {Y E₁ Z : Submodule ℝ E} [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E₁]
    (hcompl : IsCompl E₁ Z) (hZ : IsClosed (Z : Set E))
    (hdim : Module.finrank ℝ E₁ < Module.finrank ℝ Y)
    {r₁ r₂ b : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hinner : ∀ u ∈ Z, ‖u‖ = r₁ → b ≤ φ u) :
    BddBelow (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y r₂) ∧
      b ≤ fountainMinimaxLevel φ Y r₂ := by
  have : ProperSpace Y := FiniteDimensional.proper ℝ Y
  have : CompactSpace (closedBall (0 : Y) r₂) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Y) r₂)
  have hle : ∀ γ ∈ TauCeti.oddBoundaryMapSpace Y r₂, b ≤ TauCeti.pathSupremum φ γ := fun γ hγ ↦ by
    obtain ⟨x, hxZ, hxnorm⟩ :=
      exists_mem_sphere_inter_of_mem_oddBoundaryMapSpace hcompl hZ hdim hr₁ hr₁₂ hγ
    exact (hinner (γ x) hxZ hxnorm).trans (TauCeti.le_pathSupremum hφ γ x)
  exact ⟨⟨b, by rintro _ ⟨γ, hγ, rfl⟩; exact hle γ hγ⟩, le_fountainMinimaxLevel hle⟩

/-- Lower bound `b ≤ fountainMinimaxLevel φ Y r₂` from a sphere barrier on `Z ∩ sphere 0 r₁`. -/
theorem le_fountainMinimaxLevel_of_sphere_lower_bound
    {φ : E → ℝ} (hφ : Continuous φ)
    {Y E₁ Z : Submodule ℝ E} [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E₁]
    (hcompl : IsCompl E₁ Z) (hZ : IsClosed (Z : Set E))
    (hdim : Module.finrank ℝ E₁ < Module.finrank ℝ Y)
    {r₁ r₂ b : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hinner : ∀ u ∈ Z, ‖u‖ = r₁ → b ≤ φ u) :
    b ≤ fountainMinimaxLevel φ Y r₂ :=
  (bddBelow_pathSupremum_oddBoundaryMapSpace_of_sphere_lower_bound hφ hcompl hZ hdim hr₁ hr₁₂
    hinner).2

end FountainMinimaxLevel

/-! ### Deformation-free Ekeland minimax and single-level Bartsch theorem -/

section SingleLevelBartsch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Quantitative approximate critical points at `fountainMinimaxLevel`.**
Let `E` be a real Banach space, `Y ⊆ E` a finite-dimensional subspace, `R ≥ 0`, and `φ : E → ℝ`
an even $C^1$ functional. If `TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R` is
bounded below and `φ u < fountainMinimaxLevel φ Y R` on the boundary sphere `u ∈ Y, ‖u‖ = R`,
then for every `ε > 0` there exists `u : E` with `|φ u - fountainMinimaxLevel φ Y R| ≤ ε` and
`‖fderiv ℝ φ u‖ ≤ ε`. -/
theorem exists_approx_critical_point_fountainMinimaxLevel
    {Y : Submodule ℝ E} [FiniteDimensional ℝ Y] {R : ℝ} (hR : 0 ≤ R)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ u, φ (-u) = φ u)
    (hbdd : BddBelow (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R))
    (hboundary : ∀ u ∈ Y, ‖u‖ = R → φ u < fountainMinimaxLevel φ Y R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, |φ u - fountainMinimaxLevel φ Y R| ≤ ε ∧ ‖fderiv ℝ φ u‖ ≤ ε := by
  have : ProperSpace Y := FiniteDimensional.proper ℝ Y
  have : CompactSpace (closedBall (0 : Y) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Y) R)
  have : Nonempty (closedBall (0 : Y) R) := ⟨⟨0, mem_closedBall_self hR⟩⟩
  let c := fountainMinimaxLevel φ Y R; let K₀ : Set (closedBall (0 : Y) R) := {x | ‖x.val‖ = R}
  have hK₀_closed : IsClosed K₀ := isClosed_eq continuous_subtypeVal.norm continuous_const
  by_contra! hno
  obtain ⟨ε₀, hε₀_pos, hgap⟩ : ∃ ε₀ > 0, ∀ x ∈ K₀, φ (x.val : E) ≤ c - ε₀ := by
    by_cases hK₀_ne : K₀.Nonempty
    · obtain ⟨x_max, hx_mem, hx_max⟩ := hK₀_closed.isCompact.exists_isMaxOn hK₀_ne
        (hφ.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).continuousOn
      refine ⟨c - φ (x_max.val : E), sub_pos.mpr (hboundary
          (x_max.val : E) x_max.val.property hx_mem),
        fun x hx ↦ ?_⟩
      linarith [show φ (x.val : E) ≤ φ (x_max.val : E) from isMaxOn_iff.mp hx_max x hx]
    · exact ⟨1, one_pos, fun x hx ↦ (hK₀_ne ⟨x, hx⟩).elim⟩
  let η := min (ε / 2) (ε₀ / 2); have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hε₀_pos)
  let δ := min (ε / 2) (Real.sqrt η)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (Real.sqrt_pos.mpr hη_pos)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_sq_le : δ ^ 2 ≤ η :=
    (sq_le_sq' (by linarith [Real.sqrt_nonneg η]) (min_le_right _ _)).trans_eq
      (Real.sq_sqrt hη_pos.le)
  have hδ_sq_eps : δ ^ 2 ≤ ε / 2 := hδ_sq_le.trans (min_le_left _ _)
  have hδ_sq_gap : δ ^ 2 ≤ ε₀ / 2 := hδ_sq_le.trans (min_le_right _ _)
  obtain ⟨γ_init, hγ_init, -⟩ := TauCeti.exists_isApproxMinOn
    (TauCeti.nonempty_oddBoundaryMapSpace Y R) hbdd (sq_pos_of_pos hδ_pos)
  obtain ⟨γ₀, hγ₀_mem, hγ₀_le, -, hγ₀_ek⟩ := hγ_init.exists_ekeland
    (TauCeti.isClosed_oddBoundaryMapSpace Y R)
    ((TauCeti.continuous_pathSupremum hφ.continuous).lowerSemicontinuous.lowerSemicontinuousOn _)
    hbdd (sq_pos_of_pos hδ_pos) hδ_pos
  have hslope_eq : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ_pos.ne']
  rw [hslope_eq] at hγ₀_le
  have hc_le_γ₀ : c ≤ TauCeti.pathSupremum φ γ₀ :=
    fountainMinimaxLevel_le_pathSupremum hbdd hγ₀_mem
  have hγ₀_upper : TauCeti.pathSupremum φ γ₀ ≤ c + δ ^ 2 := by
    have hinit : TauCeti.pathSupremum φ γ_init ≤ c + δ ^ 2 := hγ_init.le_sInf_add
    linarith [mul_nonneg hδ_pos.le (dist_nonneg (x := γ₀) (y := γ_init))]
  let A : Set (closedBall (0 : Y) R) := {x | TauCeti.pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ x)}
  have hA_closed : IsClosed A := isClosed_le continuous_const (hφ.continuous.comp γ₀.continuous)
  have hA_symm : ∀ x ∈ A, TauCeti.negClosedBall Y R x ∈ A := fun x hx ↦ by
    change TauCeti.pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ (TauCeti.negClosedBall Y R x))
    rw [hγ₀_mem.1 x, hφ_even (γ₀ x)]; exact hx
  have hA_disj : Disjoint A K₀ := disjoint_left.mpr fun x hxA hxK₀ ↦ by
    have h1 : TauCeti.pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ x) := hxA
    rw [hγ₀_mem.2 x hxK₀] at h1; linarith [hgap x hxK₀]
  have hA_grad (x : closedBall (0 : Y) R) (hx : x ∈ A) : (3 / 2) * δ < ‖fderiv ℝ φ (γ₀ x)‖ := by
    have hlow : TauCeti.pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ x) := hx
    have hhigh := TauCeti.le_pathSupremum hφ.continuous γ₀ x
    linarith [hno (γ₀ x) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  obtain ⟨W, hW_odd, hW_bdry, hW_norm, hW_desc, hW_steep⟩ :=
    TauCeti.exists_odd_tent_pseudogradient hφ hφ_even hγ₀_mem hA_closed.isCompact hA_symm hA_disj
      (by positivity) hA_grad
  obtain ⟨t, ht_pos, ht_deform⟩ :=
    TauCeti.exists_pathSupremum_add_smul_le hφ hδ_pos hW_desc fun w hw ↦ by linarith [hW_steep w hw]
  have hdist_le : dist (γ₀ + t • W) γ₀ ≤ t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact mul_le_of_le_one_right ht_pos.le ((ContinuousMap.norm_le W zero_le_one).mpr hW_norm)
  have hek_le : TauCeti.pathSupremum φ γ₀ ≤
      TauCeti.pathSupremum φ (γ₀ + t • W) + δ * dist (γ₀ + t • W) γ₀ := by
    rcases eq_or_ne (γ₀ + t • W) γ₀ with heq | hne
    · rw [heq]; simp
    · have hlt := hγ₀_ek _ (TauCeti.add_smul_mem_oddBoundaryMapSpace hγ₀_mem hW_odd hW_bdry t) hne
      rw [hslope_eq] at hlt; exact hlt.le
  linarith [mul_le_mul_of_nonneg_left hdist_le hδ_pos.le, mul_pos hδ_pos ht_pos]

/-- **Existence of a Palais--Smale sequence at `fountainMinimaxLevel`.**
Under the hypotheses of `exists_approx_critical_point_fountainMinimaxLevel`, `φ` admits a
Palais--Smale sequence at the level `fountainMinimaxLevel φ Y R`. -/
theorem exists_isPalaisSmaleSeqAt_fountainMinimaxLevel
    {Y : Submodule ℝ E} [FiniteDimensional ℝ Y] {R : ℝ} (hR : 0 ≤ R)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ u, φ (-u) = φ u)
    (hbdd : BddBelow (TauCeti.pathSupremum φ '' TauCeti.oddBoundaryMapSpace Y R))
    (hboundary : ∀ u ∈ Y, ‖u‖ = R → φ u < fountainMinimaxLevel φ Y R) :
    ∃ u : ℕ → E, TauCeti.IsPalaisSmaleSeqAt φ (fountainMinimaxLevel φ Y R) u := by
  choose u hu_val hu_df using fun n : ℕ ↦
    exists_approx_critical_point_fountainMinimaxLevel hR hφ hφ_even hbdd hboundary
      (ε := ((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  refine ⟨u, TauCeti.isPalaisSmaleSeqAt_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) hu_df⟩⟩

/-- **Single-level Bartsch minimax critical-point theorem.**
Let `E` be a real Banach space, `φ : E → ℝ` an even $C^1$ functional, and `Y, E₁, Z ⊆ E`
subspaces with `Y` and `E₁` finite-dimensional, `E₁ ⊕ Z = E`, `Z` closed, and
`Module.finrank ℝ E₁ < Module.finrank ℝ Y`. If `0 < r₁ < r₂`, `a < b`, `φ u ≤ a` on
`Y ∩ sphere 0 r₂`, `b ≤ φ u` on `Z ∩ sphere 0 r₁`, and `φ` satisfies the Palais--Smale condition
at `c = fountainMinimaxLevel φ Y r₂`, then `c` is a critical value with `b ≤ c`. -/
theorem exists_critical_of_bartsch_level
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ u, φ (-u) = φ u)
    {Y E₁ Z : Submodule ℝ E} [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E₁]
    (hcompl : IsCompl E₁ Z) (hZ : IsClosed (Z : Set E))
    (hdim : Module.finrank ℝ E₁ < Module.finrank ℝ Y)
    {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hab : a < b)
    (hbdry : ∀ u ∈ Y, ‖u‖ = r₂ → φ u ≤ a)
    (hinner : ∀ u ∈ Z, ‖u‖ = r₁ → b ≤ φ u)
    (hps : TauCeti.IsPalaisSmaleAt φ (fountainMinimaxLevel φ Y r₂)) :
    ∃ u : E, φ u = fountainMinimaxLevel φ Y r₂ ∧ b ≤ φ u ∧ fderiv ℝ φ u = 0 := by
  obtain ⟨hbdd, hb_le⟩ := bddBelow_pathSupremum_oddBoundaryMapSpace_of_sphere_lower_bound
    hφ.continuous hcompl hZ hdim hr₁ hr₁₂ hinner
  obtain ⟨seq, hseq⟩ := exists_isPalaisSmaleSeqAt_fountainMinimaxLevel (hr₁.trans hr₁₂).le hφ
    hφ_even hbdd fun u hu hnorm ↦ (hbdry u hu hnorm).trans_lt (hab.trans_le hb_le)
  obtain ⟨u, σ, hσ, hlim⟩ := hps seq hseq
  have hφu : φ u = fountainMinimaxLevel φ Y r₂ := tendsto_nhds_unique
    ((hφ.continuous.tendsto u).comp hlim) (hseq.tendsto_apply.comp hσ.tendsto_atTop)
  exact ⟨u, hφu, hφu ▸ hb_le, tendsto_nhds_unique
    (((hφ.continuous_fderiv one_ne_zero).tendsto u).comp hlim)
    (hseq.tendsto_fderiv.comp hσ.tendsto_atTop)⟩

end SingleLevelBartsch

/-! ### Bartsch's Fountain Theorem -/

section BartschFountain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bartsch's Fountain Theorem (levelwise positive Palais--Smale form).**
Let `E` be a real Banach space and `φ : E → ℝ` an even $C^1$ functional satisfying the
Palais--Smale condition at every positive level `c > 0`. Suppose `(Y n, E₁ n, Z n)` are subspace
triples with `Y n` and `E₁ n` finite-dimensional, `E₁ n ⊕ Z n = E`, `Z n` closed, and
`Module.finrank ℝ (E₁ n) < Module.finrank ℝ (Y n)`, and `0 < r₁ n < r₂ n` satisfy `φ u ≤ 0` on
`Y n ∩ sphere 0 (r₂ n)` while `inf_{u ∈ Z n, ‖u‖ = r₁ n} φ u → +∞`. Then `φ` has a sequence of
critical points with critical values diverging to `+∞`. -/
theorem bartsch_fountain_of_isPalaisSmaleAt_pos
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ u, φ (-u) = φ u)
    (hps : ∀ c > 0, TauCeti.IsPalaisSmaleAt φ c)
    {Y E₁ Z : ℕ → Submodule ℝ E}
    (hY_fin : ∀ n, FiniteDimensional ℝ (Y n))
    (hE₁_fin : ∀ n, FiniteDimensional ℝ (E₁ n))
    (hcompl : ∀ n, IsCompl (E₁ n) (Z n))
    (hZ_closed : ∀ n, IsClosed (Z n : Set E))
    (hdim : ∀ n, Module.finrank ℝ (E₁ n) < Module.finrank ℝ (Y n))
    {r₁ r₂ : ℕ → ℝ} (hr : ∀ n, 0 < r₁ n ∧ r₁ n < r₂ n)
    (hbdry : ∀ n, ∀ u ∈ Y n, ‖u‖ = r₂ n → φ u ≤ 0)
    (hinner : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ Z n, ‖u‖ = r₁ n → M ≤ φ u) :
    ∃ u : ℕ → E, (∀ n, fderiv ℝ φ (u n) = 0) ∧
      Tendsto (fun n ↦ φ (u n)) atTop atTop := by
  have hex (k : ℕ) : ∃ u : E, fderiv ℝ φ u = 0 ∧ (k : ℝ) + 1 ≤ φ u := by
    obtain ⟨N, hN⟩ := hinner ((k : ℝ) + 1)
    have := hY_fin N; have := hE₁_fin N
    have hc_pos : 0 < fountainMinimaxLevel φ (Y N) (r₂ N) :=
      (by positivity : (0 : ℝ) < (k : ℝ) + 1).trans_le <|
        le_fountainMinimaxLevel_of_sphere_lower_bound hφ.continuous (hcompl N) (hZ_closed N)
          (hdim N) (hr N).1 (hr N).2 (hN N le_rfl)
    obtain ⟨u, _, hge, hcrit⟩ := exists_critical_of_bartsch_level hφ hφ_even (hcompl N)
      (hZ_closed N) (hdim N) (hr N).1 (hr N).2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (hbdry N) (hN N le_rfl) (hps _ hc_pos)
    exact ⟨u, hcrit, hge⟩
  choose u hu_crit hu_ge using hex
  exact ⟨u, hu_crit,
    tendsto_atTop_mono hu_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩

/-- **Bartsch's Fountain Theorem (global Palais--Smale form).**
Under the hypotheses of `bartsch_fountain_of_isPalaisSmaleAt_pos` with the global Palais--Smale
condition `TauCeti.IsPalaisSmale φ`, `φ` admits a sequence of critical points with critical values
diverging to `+∞`. -/
theorem bartsch_fountain
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ u, φ (-u) = φ u)
    (hps : TauCeti.IsPalaisSmale φ)
    {Y E₁ Z : ℕ → Submodule ℝ E}
    (hY_fin : ∀ n, FiniteDimensional ℝ (Y n))
    (hE₁_fin : ∀ n, FiniteDimensional ℝ (E₁ n))
    (hcompl : ∀ n, IsCompl (E₁ n) (Z n))
    (hZ_closed : ∀ n, IsClosed (Z n : Set E))
    (hdim : ∀ n, Module.finrank ℝ (E₁ n) < Module.finrank ℝ (Y n))
    {r₁ r₂ : ℕ → ℝ} (hr : ∀ n, 0 < r₁ n ∧ r₁ n < r₂ n)
    (hbdry : ∀ n, ∀ u ∈ Y n, ‖u‖ = r₂ n → φ u ≤ 0)
    (hinner : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ Z n, ‖u‖ = r₁ n → M ≤ φ u) :
    ∃ u : ℕ → E, (∀ n, fderiv ℝ φ (u n) = 0) ∧
      Tendsto (fun n ↦ φ (u n)) atTop atTop :=
  bartsch_fountain_of_isPalaisSmaleAt_pos hφ hφ_even (fun c _ ↦ hps.isPalaisSmaleAt c)
    hY_fin hE₁_fin hcompl hZ_closed hdim hr hbdry hinner

/-- If `r₁ n → +∞` and `r₁ n < r₂ n` for all `n`, then `r₁ n < r₂ (n + 1)` holds for arbitrarily
large `n`. -/
private lemma exists_ge_lt_next_radius {r₁ r₂ : ℕ → ℝ}
    (hlim : Tendsto r₁ atTop atTop) (hr : ∀ n, r₁ n < r₂ n) (N : ℕ) :
    ∃ n ≥ N, r₁ n < r₂ (n + 1) := by
  by_contra! hle
  have hdec : ∀ k : ℕ, r₁ (N + k) ≤ r₁ N := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc]; linarith [hr (N + k + 1), hle (N + k) (Nat.le_add_right N k)]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (r₁ N + 1))
  linarith [hN₁ (N + N₁) (Nat.le_add_left N₁ N), hdec N₁]

/-- **Complemented-index Bartsch Fountain Theorem.**
For an ascending sequence of finite-dimensional subspaces `Y n` with closed complements `Z n`
(`IsCompl (Y n) (Z n)` and `finrank ℝ (Y n) < finrank ℝ (Y (n + 1))`), let `φ : E → ℝ` be even,
$C^1$, satisfy `TauCeti.IsPalaisSmale φ`, and be bounded above on bounded sets. If `0 < r₁ n < r₂ n`
satisfy `φ u ≤ 0` on `Y n ∩ sphere 0 (r₂ n)` and `inf_{u ∈ Z n, ‖u‖ = r₁ n} φ u → +∞`, then
`r₁ n → +∞`, `r₁ n < r₂ (n + 1)` holds for infinitely many `n`, and `φ` possesses a sequence of
critical points with critical values diverging to `+∞`. -/
theorem bartsch_fountain_of_bddAbove_ball
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_even : ∀ u, φ (-u) = φ u)
    (hps : TauCeti.IsPalaisSmale φ)
    (hbdd_ball : ∀ R : ℝ, ∃ M : ℝ, ∀ u : E, ‖u‖ ≤ R → φ u ≤ M)
    {Y Z : ℕ → Submodule ℝ E}
    (hY_fin : ∀ n, FiniteDimensional ℝ (Y n))
    (hcompl : ∀ n, IsCompl (Y n) (Z n))
    (hZ_closed : ∀ n, IsClosed (Z n : Set E))
    (hdim : ∀ n, Module.finrank ℝ (Y n) < Module.finrank ℝ (Y (n + 1)))
    {r₁ r₂ : ℕ → ℝ} (hr : ∀ n, 0 < r₁ n ∧ r₁ n < r₂ n)
    (hbdry : ∀ n, ∀ u ∈ Y n, ‖u‖ = r₂ n → φ u ≤ 0)
    (hinner : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ Z n, ‖u‖ = r₁ n → M ≤ φ u) :
    ∃ u : ℕ → E, (∀ n, fderiv ℝ φ (u n) = 0) ∧
      Tendsto (fun n ↦ φ (u n)) atTop atTop := by
  have hZ_sphere (n : ℕ) : ∃ u ∈ Z n, ‖u‖ = r₁ n := by
    have hZ_ne : Z n ≠ ⊥ := fun hbot ↦ by
      have htop : Y n = ⊤ := by simpa [hbot] using (hcompl n).sup_eq_top
      have := hY_fin n; exact (hdim n).not_ge (Submodule.finrank_mono (htop.symm ▸ le_top))
    obtain ⟨v, hvZ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ_ne
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨(r₁ n * ‖v‖⁻¹) • v, (Z n).smul_mem _ hvZ, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hr n).1.le (inv_nonneg.mpr hnv.le)),
      mul_assoc, inv_mul_cancel₀ hnv.ne', mul_one]
  have hr₁_tendsto : Tendsto r₁ atTop atTop := Filter.tendsto_atTop.mpr fun R ↦ by
    obtain ⟨M, hM⟩ := hbdd_ball R; obtain ⟨N, hN⟩ := hinner (M + 1)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    by_contra hlt; push Not at hlt; obtain ⟨u, huZ, hunorm⟩ := hZ_sphere n
    linarith [hN n hn u huZ hunorm, hM u (hunorm.le.trans hlt.le)]
  have hex (k : ℕ) : ∃ u : E, fderiv ℝ φ u = 0 ∧ (k : ℝ) + 1 ≤ φ u := by
    obtain ⟨N, hN⟩ := hinner ((k : ℝ) + 1)
    obtain ⟨n, hn, hr_shift⟩ := exists_ge_lt_next_radius hr₁_tendsto (fun m ↦ (hr m).2) N
    have := hY_fin (n + 1); have := hY_fin n
    obtain ⟨u, _, hge, hcrit⟩ := exists_critical_of_bartsch_level hφ hφ_even (hcompl n)
      (hZ_closed n) (hdim n) (hr n).1 hr_shift (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (hbdry (n + 1)) (hN n hn) (hps.isPalaisSmaleAt _)
    exact ⟨u, hcrit, hge⟩
  choose u hu_crit hu_ge using hex
  exact ⟨u, hu_crit,
    tendsto_atTop_mono hu_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩

end BartschFountain

/-! ### Domain-authentic infinite-dimensional witness and sharpness counterexamples -/

section Witnesses

private lemma inv_sq_le_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ^ 2 ≤ a⁻¹ ^ 2 := by
  have := inv_anti₀ ha hab; nlinarith [inv_nonneg.mpr (ha.le.trans hab)]

private lemma lp_summable_sq (u : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k : ℕ ↦ (u k) ^ 2 :=
  (lp.summable_inner u u).congr fun k ↦ by simp [sq]

private lemma lp_norm_sq_eq_tsum (u : lp (fun _ : ℕ ↦ ℝ) 2) : ‖u‖ ^ 2 = ∑' k : ℕ, (u k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma lp_norm_sq_le {u v : lp (fun _ : ℕ ↦ ℝ) 2} {c : ℝ}
    (h : ∀ k, (u k) ^ 2 ≤ c * (v k) ^ 2) : ‖u‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
  exact (lp_summable_sq u).tsum_le_tsum h ((lp_summable_sq v).mul_left c)

private lemma lp_norm_le {u v : lp (fun _ : ℕ ↦ ℝ) 2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, (u k) ^ 2 ≤ c ^ 2 * (v k) ^ 2) : ‖u‖ ≤ c * ‖v‖ := by
  have hsq : ‖u‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by rw [mul_pow]; exact lp_norm_sq_le h
  nlinarith [norm_nonneg u, norm_nonneg v, mul_nonneg hc (norm_nonneg v)]

private lemma memℓp_l2DiagOp (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * u k) 2 :=
  u.memℓp.mono' fun k ↦ by
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))

/-- Compact diagonal contraction `(T u)_k = (k + 1)⁻¹ u_k` on `ℓ²(ℕ, ℝ)`. -/
private noncomputable def l2DiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ ((k : ℝ) + 1)⁻¹ * u k, memℓp_l2DiagOp u⟩
      map_add' := fun _ _ ↦ by ext k; exact mul_add _ _ _
      map_smul' := fun _ _ ↦ by ext k; exact mul_left_comm _ _ _ }
    1 fun u ↦ lp_norm_le zero_le_one fun k ↦ by
      change (((k : ℝ) + 1)⁻¹ * u k) ^ 2 ≤ 1 ^ 2 * (u k) ^ 2
      have h1 : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by
        simpa using inv_sq_le_inv_sq one_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [mul_pow]; nlinarith [sq_nonneg (u k)]

private lemma l2DiagOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    l2DiagOp u k = ((k : ℝ) + 1)⁻¹ * u k := rfl

private lemma l2DiagOp_norm_le (u : lp (fun _ : ℕ ↦ ℝ) 2) : ‖l2DiagOp u‖ ≤ ‖u‖ := by
  have h1 : ‖l2DiagOp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (l2DiagOp.le_opNorm u).trans (by nlinarith [norm_nonneg u])

private lemma l2DiagOp_symm (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    @inner ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ (l2DiagOp u) v =
      @inner ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ u (l2DiagOp v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext k; simp only [RCLike.inner_apply, conj_trivial, l2DiagOp_apply]; ring

private def l2HeadSub (n : ℕ) : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  { carrier := {u | ∀ k, n < k → u k = 0}, zero_mem' := fun _ _ ↦ by simp
    add_mem' := fun hu hv k hk ↦ by simp [hu k hk, hv k hk]
    smul_mem' := fun _ _ hu k hk ↦ by simp [hu k hk] }

private def l2TailSub (n : ℕ) : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  { carrier := {u | ∀ k, k ≤ n → u k = 0}, zero_mem' := fun _ _ ↦ by simp
    add_mem' := fun hu hv k hk ↦ by simp [hu k hk, hv k hk]
    smul_mem' := fun _ _ hu k hk ↦ by simp [hu k hk] }

private noncomputable def l2Trunc (n : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ if k ≤ n then u k else 0, u.memℓp.mono' fun k ↦ by split_ifs <;> simp⟩

private lemma l2Trunc_mem_head (n : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) : l2Trunc n u ∈ l2HeadSub n :=
  fun k hk ↦ by change (if k ≤ n then u k else 0) = 0; split_ifs with h <;> [omega; rfl]

private lemma sub_l2Trunc_mem_tail (n : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    u - l2Trunc n u ∈ l2TailSub n := fun k hk ↦ by
  change u k - (if k ≤ n then u k else 0) = 0
  rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, sub_self]

private lemma l2Trunc_norm_le (n : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) : ‖l2Trunc n u‖ ≤ ‖u‖ := by
  simpa using lp_norm_le (u := l2Trunc n u) (v := u) zero_le_one fun k ↦ by
    change (if k ≤ n then u k else 0) ^ 2 ≤ 1 ^ 2 * (u k) ^ 2
    split_ifs <;> nlinarith [sq_nonneg (u k)]

private lemma sub_l2Trunc_norm_le (n : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖u - l2Trunc n u‖ ≤ ‖u‖ := by
  simpa using lp_norm_le (u := u - l2Trunc n u) (v := u) zero_le_one fun k ↦ by
    change (u k - if k ≤ n then u k else 0) ^ 2 ≤ 1 ^ 2 * (u k) ^ 2
    split_ifs <;> nlinarith [sq_nonneg (u k)]

private lemma l2HeadSub_finDim_and_finrank (n : ℕ) :
    FiniteDimensional ℝ (l2HeadSub n) ∧ Module.finrank ℝ (l2HeadSub n) = n + 1 := by
  let e : l2HeadSub n ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun u i ↦ u.val i.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦
        ⟨⟨fun k ↦ if h : k < n + 1 then v ⟨k, h⟩ else 0,
            (memℓp_zero_iff.mpr <| (Set.finite_lt_nat (n + 1)).subset fun k hk ↦ by
              by_contra hge; exact hk (dite_eq_right_iff.mpr fun h ↦ (hge h).elim)).of_exponent_ge
              zero_le⟩, fun k hk ↦ dite_eq_right_iff.mpr fun h ↦ (by omega : False).elim⟩
      left_inv := fun u ↦ by
        ext k; change (if _ : k < n + 1 then u.val k else 0) = u.val k
        split_ifs with h <;> [rfl; exact (u.property k (by omega)).symm]
      right_inv := fun v ↦ by
        ext i; change (if h : i.val < n + 1 then v ⟨i.val, h⟩ else 0) = v i
        split_ifs with h <;> [rfl; exact (h i.isLt).elim] }
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans (Module.finrank_fin_fun ℝ)⟩

private lemma l2DiagOp_norm_tail_le (n : ℕ) {u : lp (fun _ : ℕ ↦ ℝ) 2} (hu : u ∈ l2TailSub n) :
    ‖l2DiagOp u‖ ≤ ((n : ℝ) + 2)⁻¹ * ‖u‖ :=
  lp_norm_le (inv_nonneg.mpr (by positivity)) fun k ↦ by
    rw [l2DiagOp_apply, mul_pow]
    exact if hk : k ≤ n then by simp [hu k hk] else mul_le_mul_of_nonneg_right
      (inv_sq_le_inv_sq (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ k + 1)))
      (sq_nonneg _)

private lemma l2DiagOp_norm_sq_head_ge (n : ℕ) {u : lp (fun _ : ℕ ↦ ℝ) 2}
    (hu : u ∈ l2HeadSub n) : ((n : ℝ) + 1)⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ‖l2DiagOp u‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
  refine ((lp_summable_sq u).mul_left _).tsum_le_tsum (fun k ↦ ?_) (lp_summable_sq _)
  rw [l2DiagOp_apply, mul_pow]
  exact if hk : n < k then by simp [hu k hk] else mul_le_mul_of_nonneg_right
    (inv_sq_le_inv_sq (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ n + 1))) (sq_nonneg _)

private lemma totallyBounded_l2DiagOp_sq_image (B : ℝ) (hB : 0 ≤ B) :
    TotallyBounded ((fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ l2DiagOp (l2DiagOp u)) ''
      closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) B) := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ε)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have htail_lt : ((N : ℝ) + 2)⁻¹ ^ 2 * B < ε / 2 := by
    have hle1 : ((N : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hlt : ((N : ℝ) + 2)⁻¹ * B < ε / 2 := by
      rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hN_pos]; nlinarith [(div_lt_iff₀ hε).mp hN]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [inv_nonneg.mpr hN_pos.le]) hB).trans_lt hlt
  have := (l2HeadSub_finDim_and_finrank N).1; have := FiniteDimensional.proper ℝ (l2HeadSub N)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    ((isCompact_closedBall (0 : l2HeadSub N) B).image continuous_subtypeVal).totallyBounded
    (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu_le : ‖u‖ ≤ B := mem_closedBall_zero_iff.mp hu
  let v := l2DiagOp (l2DiagOp u); let p := l2Trunc N v
  have hp_norm : ‖p‖ ≤ B :=
    (l2Trunc_norm_le N v).trans ((l2DiagOp_norm_le _).trans ((l2DiagOp_norm_le u).trans hu_le))
  obtain ⟨y, hy_t, hp_ball⟩ := mem_iUnion₂.mp (ht_cov
    ⟨⟨p, l2Trunc_mem_head N v⟩, mem_closedBall_zero_iff.mpr hp_norm, rfl⟩)
  have htail_norm : ‖v - p‖ ≤ ((N : ℝ) + 2)⁻¹ ^ 2 * B := by
    have hvp : v - p = l2DiagOp (l2DiagOp (u - l2Trunc N u)) := by
      ext k; change v k - (if k ≤ N then v k else 0) =
        ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1)⁻¹ * (u k - if k ≤ N then u k else 0))
      split_ifs <;> simp [v, l2DiagOp_apply]
    have htail1 : l2DiagOp (u - l2Trunc N u) ∈ l2TailSub N := fun k hk ↦ by
      rw [l2DiagOp_apply, sub_l2Trunc_mem_tail N u k hk, mul_zero]
    rw [hvp, sq, mul_assoc]
    exact (l2DiagOp_norm_tail_le N htail1).trans <| mul_le_mul_of_nonneg_left
      ((l2DiagOp_norm_tail_le N (sub_l2Trunc_mem_tail N u)).trans
        (mul_le_mul_of_nonneg_left ((sub_l2Trunc_norm_le N u).trans hu_le) (by positivity)))
      (by positivity)
  refine mem_iUnion₂.mpr ⟨y, hy_t, Metric.mem_ball.mpr ?_⟩
  calc dist v y ≤ ‖v - p‖ + dist p y := by rw [← dist_eq_norm]; exact dist_triangle v p y
    _ < ε / 2 + ε / 2 := add_lt_add (htail_norm.trans_lt htail_lt) (Metric.mem_ball.mp hp_ball)
    _ = ε := add_halves ε

private lemma hasFDerivAt_l2Witness (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasFDerivAt (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖l2DiagOp x‖ ^ 4)
      (innerSL ℝ (u - ‖l2DiagOp u‖ ^ 2 • l2DiagOp (l2DiagOp u))) u := by
  have h4 : HasFDerivAt (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖l2DiagOp x‖ ^ 4)
      ((2 * ‖l2DiagOp u‖ ^ 2) • (2 • (innerSL ℝ (l2DiagOp u)).comp l2DiagOp)) u := by
    rw [show (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖l2DiagOp x‖ ^ 4) = fun x ↦ (‖l2DiagOp x‖ ^ 2) ^ 2 by
      ext x; ring]
    convert l2DiagOp.hasFDerivAt.norm_sq.pow 2 using 1; ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; ring
  convert ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ)).sub
    (h4.const_mul (1 / 4 : ℝ)) using 1; ext v
  simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.sub_apply,
    Pi.smul_apply, Function.comp_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul, l2DiagOp_symm]; ring

private lemma isPalaisSmale_l2Witness :
    TauCeti.IsPalaisSmale
      (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖l2DiagOp x‖ ^ 4) := by
  let φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖l2DiagOp x‖ ^ 4
  intro c u hu
  have hdf (x) : fderiv ℝ φ x = innerSL ℝ (x - ‖l2DiagOp x‖ ^ 2 • l2DiagOp (l2DiagOp x)) :=
    (hasFDerivAt_l2Witness x).fderiv
  have hnorm_df (x) : ‖fderiv ℝ φ x‖ = ‖x - ‖l2DiagOp x‖ ^ 2 • l2DiagOp (l2DiagOp x)‖ := by
    rw [hdf x]; exact (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).norm_map _
  have hid (x) : 4 * φ x - fderiv ℝ φ x x = ‖x‖ ^ 2 := by
    rw [hdf x, innerSL_apply_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, l2DiagOp_symm (l2DiagOp x) x, real_inner_self_eq_norm_sq]
    dsimp only [φ]; ring
  obtain ⟨B, hB_nonneg, hB⟩ : ∃ B ≥ 0, ∀ n, ‖u n‖ ≤ B := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu.tendsto_apply 1 one_pos
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu.tendsto_norm_fderiv 1 one_pos
    let N := max N₁ N₂; let B₀ : ℝ := 4 * |c| + 5
    have htail : ∀ n ≥ N, ‖u n‖ ≤ B₀ := fun n hn ↦ by
      have h1 : |φ (u n) - c| < 1 := by
        simpa only [Function.comp_def, Real.dist_eq] using hN₁ n ((le_max_left _ _).trans hn)
      have h2 : ‖fderiv ℝ φ (u n)‖ < 1 := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
          hN₂ n ((le_max_right _ _).trans hn)
      have h4 : |fderiv ℝ φ (u n) (u n)| ≤ ‖fderiv ℝ φ (u n)‖ * ‖u n‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ φ (u n)) (u n)
      by_contra hgt; push Not at hgt
      nlinarith [hid (u n), (abs_lt.mp h1).2, le_abs_self c, neg_abs_le (fderiv ℝ φ (u n) (u n)),
        norm_nonneg (u n), abs_nonneg c]
    refine ⟨max B₀ (∑ i ∈ Finset.range N, ‖u i‖),
      le_trans (by dsimp only [B₀]; linarith [abs_nonneg c]) (le_max_left _ _), fun n ↦
        if hn : n < N then
          (Finset.single_le_sum (fun i _ ↦ norm_nonneg (u i)) (Finset.mem_range.mpr hn)).trans
            (le_max_right _ _)
        else (htail n (not_lt.mp hn)).trans (le_max_left _ _)⟩
  have hK : IsCompact (closure ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ l2DiagOp (l2DiagOp x)) ''
      closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) B)) := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_l2DiagOp_sq_image B hB_nonneg).closure, isClosed_closure.isComplete⟩
  obtain ⟨z, _, σ₁, hσ₁, hlim_z⟩ := hK.isSeqCompact fun n ↦
    subset_closure ⟨u n, mem_closedBall_zero_iff.mpr (hB n), rfl⟩
  obtain ⟨lam, _, σ₂, hσ₂, hlim_lam⟩ := isCompact_Icc.isSeqCompact
    (s := Icc (0 : ℝ) (B ^ 2)) (x := fun n ↦ ‖l2DiagOp (u (σ₁ n))‖ ^ 2) fun n ↦
      ⟨sq_nonneg _, by
        have := (l2DiagOp_norm_le _).trans (hB (σ₁ n))
        nlinarith [norm_nonneg (l2DiagOp (u (σ₁ n)))]⟩
  refine ⟨lam • z, σ₁ ∘ σ₂, hσ₁.comp hσ₂, ?_⟩
  have hdiff_lim : Tendsto (fun j ↦ u ((σ₁ ∘ σ₂) j) - ‖l2DiagOp (u ((σ₁ ∘ σ₂) j))‖ ^ 2 •
      l2DiagOp (l2DiagOp (u ((σ₁ ∘ σ₂) j)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun j ↦ ‖u ((σ₁ ∘ σ₂) j) - ‖l2DiagOp (u ((σ₁ ∘ σ₂) j))‖ ^ 2 •
        l2DiagOp (l2DiagOp (u ((σ₁ ∘ σ₂) j)))‖) =
        fun j ↦ ‖fderiv ℝ φ (u ((σ₁ ∘ σ₂) j))‖ from funext fun j ↦ (hnorm_df _).symm]
    exact hu.tendsto_norm_fderiv.comp (hσ₁.comp hσ₂).tendsto_atTop
  simpa only [Function.comp_def, add_sub_cancel, add_zero] using
    (hlim_lam.smul (hlim_z.comp hσ₂.tendsto_atTop)).add hdiff_lim

/-- **Domain-authentic infinite-dimensional witness for Bartsch's Fountain Theorem on `ℓ²(ℕ, ℝ)`.**
The even smooth functional `φ(u) = (1 / 2) ‖u‖² - (1 / 4) ‖T u‖⁴` (with compact diagonal operator
`(T u)_k = (k + 1)⁻¹ u_k`) on `ℓ²(ℕ, ℝ)` satisfies every hypothesis of
`bartsch_fountain_of_bddAbove_ball` and `bartsch_fountain`, including global
`TauCeti.IsPalaisSmale φ`, and admits critical points with critical values diverging to `+∞`. -/
theorem exists_bartsch_fountain_witness_l2 :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (φ : E → ℝ) (Y Z : ℕ → Submodule ℝ E) (r₁ r₂ : ℕ → ℝ),
      ¬ FiniteDimensional ℝ E ∧ ContDiff ℝ 1 φ ∧ (∀ u, φ (-u) = φ u) ∧ TauCeti.IsPalaisSmale φ ∧
      (∀ R : ℝ, ∃ M : ℝ, ∀ u : E, ‖u‖ ≤ R → φ u ≤ M) ∧
      (∀ n, FiniteDimensional ℝ (Y n)) ∧ (∀ n, IsCompl (Y n) (Z n)) ∧
      (∀ n, IsClosed (Z n : Set E)) ∧
      (∀ n, Module.finrank ℝ (Y n) < Module.finrank ℝ (Y (n + 1))) ∧
      (∀ n, 0 < r₁ n ∧ r₁ n < r₂ n) ∧
      (∀ n, ∀ u ∈ Y n, ‖u‖ = r₂ n → φ u ≤ 0) ∧
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ Z n, ‖u‖ = r₁ n → M ≤ φ u) ∧
      ∃ u : ℕ → E, (∀ n, fderiv ℝ φ (u n) = 0) ∧ Tendsto (fun n ↦ φ (u n)) atTop atTop := by
  intro E
  let φ : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 4 : ℝ) * ‖l2DiagOp u‖ ^ 4
  let r₁ : ℕ → ℝ := fun n ↦ (n : ℝ) + 2; let r₂ : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 2) ^ 2
  have hinf : ¬ FiniteDimensional ℝ E := fun _ ↦ by
    have hle : Module.finrank ℝ E + 1 ≤ Module.finrank ℝ E :=
      (l2HeadSub_finDim_and_finrank (Module.finrank ℝ E)).2 ▸
        Submodule.finrank_le (l2HeadSub (Module.finrank ℝ E))
    omega
  have hφ_c1 : ContDiff ℝ 1 φ := by
    convert (contDiff_const (c := (1 / 2 : ℝ)).mul ((contDiff_id.inner ℝ contDiff_id).of_le le_top))
      |>.sub (contDiff_const (c := (1 / 4 : ℝ)).mul
        (((l2DiagOp.contDiff.inner ℝ l2DiagOp.contDiff).of_le le_top).pow 2)) using 1
    ext u; dsimp only [φ, id_eq]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have hφ_even : ∀ u, φ (-u) = φ u := fun u ↦ by simp [φ]
  have hbdd_ball : ∀ R : ℝ, ∃ M : ℝ, ∀ u : E, ‖u‖ ≤ R → φ u ≤ M := fun R ↦
    ⟨(1 / 2 : ℝ) * (max R 0) ^ 2, fun u hu ↦ by
      have := hu.trans (le_max_left R 0)
      dsimp only [φ]; nlinarith [norm_nonneg u, sq_nonneg (‖l2DiagOp u‖ ^ 2)]⟩
  have hY_fin (n : ℕ) : FiniteDimensional ℝ (l2HeadSub n) := (l2HeadSub_finDim_and_finrank n).1
  have hcompl (n : ℕ) : IsCompl (l2HeadSub n) (l2TailSub n) :=
    ⟨Submodule.disjoint_def.mpr fun u huY huZ ↦ by
        ext k; exact if hk : k ≤ n then huZ k hk else huY k (not_le.mp hk),
      codisjoint_iff.mpr <| eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr
        ⟨l2Trunc n u, l2Trunc_mem_head n u, u - l2Trunc n u, sub_l2Trunc_mem_tail n u,
          add_sub_cancel _ _⟩⟩
  have hZ_closed (n : ℕ) : IsClosed (l2TailSub n : Set E) := by
    rw [show (l2TailSub n : Set E) =
        ⋂ k : ℕ, ⋂ _ : k ≤ n, {u : E | lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k u = 0} by
      ext u; change (∀ k, k ≤ n → u k = 0) ↔ _; simp [lp.evalCLM]]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous continuous_const
  have hdim (n : ℕ) : Module.finrank ℝ (l2HeadSub n) < Module.finrank ℝ (l2HeadSub (n + 1)) := by
    rw [(l2HeadSub_finDim_and_finrank n).2, (l2HeadSub_finDim_and_finrank (n + 1)).2]; omega
  have hr (n : ℕ) : 0 < r₁ n ∧ r₁ n < r₂ n := by
    dsimp only [r₁, r₂]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hbdry (n : ℕ) (u : E) (hu : u ∈ l2HeadSub n) (hnorm : ‖u‖ = r₂ n) : φ u ≤ 0 := by
    have h1 := (mul_le_mul_of_nonneg_right
      (inv_sq_le_inv_sq (by positivity) (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2))
      (sq_nonneg ‖u‖)).trans (l2DiagOp_norm_sq_head_ge n hu)
    have h2 : ((n : ℝ) + 2)⁻¹ ^ 2 * ‖u‖ ^ 2 = 2 * ‖u‖ := by rw [hnorm]; dsimp only [r₂]; field_simp
    have hTu4 : 4 * ‖u‖ ^ 2 ≤ ‖l2DiagOp u‖ ^ 4 := by
      rw [show ‖l2DiagOp u‖ ^ 4 = (‖l2DiagOp u‖ ^ 2) ^ 2 by ring]; nlinarith [norm_nonneg u]
    dsimp only [φ]; linarith [sq_nonneg ‖u‖]
  have hinner (M : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ l2TailSub n, ‖u‖ = r₁ n → M ≤ φ u := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 + 1)
    refine ⟨N, fun n hn u hu hnorm ↦ ?_⟩
    have hTu_le : ‖l2DiagOp u‖ ≤ 1 := (l2DiagOp_norm_tail_le n hu).trans_eq <| by
      rw [hnorm]; dsimp only [r₁]; field_simp
    have hTu4_le : ‖l2DiagOp u‖ ^ 4 ≤ 1 := by
      have h2 : ‖l2DiagOp u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (l2DiagOp u)]
      nlinarith [sq_nonneg ‖l2DiagOp u‖]
    have hM_lt : M + 1 < (n : ℝ) := (by linarith [le_max_left M 0] : M + 1 ≤ max M 0 + 1).trans_lt
      (hN.trans_le (Nat.cast_le.mpr hn))
    dsimp only [φ]; rw [hnorm]; dsimp only [r₁]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨φ, l2HeadSub, l2TailSub, r₁, r₂, hinf, hφ_c1, hφ_even, isPalaisSmale_l2Witness,
    hbdd_ball, hY_fin, hcompl, hZ_closed, hdim, hr, hbdry, hinner,
    bartsch_fountain_of_bddAbove_ball hφ_c1 hφ_even isPalaisSmale_l2Witness hbdd_ball hY_fin
      hcompl hZ_closed hdim hr hbdry hinner⟩

private noncomputable def euclid2P (i : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) i

private noncomputable def euclid2E (i : Fin 2) := EuclideanSpace.single i (1 : ℝ)

private lemma euclid2_norm_single (i : Fin 2) : ‖euclid2E i‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 i

private lemma euclid2_proj_single (i j : Fin 2) :
    euclid2P i (euclid2E j) = if i = j then 1 else 0 := by
  simp [euclid2P, euclid2E, PiLp.single_apply]

private lemma euclid2_hasFDerivAt_proj_sq (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x ↦ (euclid2P i x) ^ 2) ((2 * euclid2P i u) • euclid2P i) u := by
  simpa [pow_one, mul_comm] using (euclid2P i).hasFDerivAt.pow 2

private lemma euclid2_mem_span_single {i : Fin 2} {u : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hu : u ∈ ℝ ∙ euclid2E i) (hnorm : ‖u‖ = r) :
    (euclid2P i u) ^ 2 = r ^ 2 ∧ ∀ j ≠ i, euclid2P j u = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [norm_smul, euclid2_norm_single, mul_one, Real.norm_eq_abs] at hnorm
  exact ⟨by simp [euclid2_proj_single, ← sq_abs, hnorm],
    fun j hji ↦ by simp [euclid2_proj_single, hji]⟩

private lemma euclid2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (euclid2P 0 u) ^ 2 + (euclid2P 1 u) ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
  change ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2; simpa only [Real.norm_eq_abs, sq_abs] using h

private lemma euclid2_abs_apply_le_opNorm (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (i : Fin 2) :
    |L (euclid2E i)| ≤ ‖L‖ := by
  simpa only [euclid2_norm_single, mul_one, Real.norm_eq_abs] using L.le_opNorm (euclid2E i)

/-- **Sharpness of evenness in the Bartsch minimax theorem.**
On `EuclideanSpace ℝ (Fin 2)`, the smooth non-even functional `φ(x, y) = 2 - x² + y` satisfies
every geometric and compactness hypothesis of `exists_critical_of_bartsch_level` (including global
`TauCeti.IsPalaisSmale φ`), yet possesses no critical points at all. -/
theorem not_bartsch_fountain_without_even :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (φ : E → ℝ) (Y E₁ Z : Submodule ℝ E) (r₁ r₂ a b : ℝ),
      ContDiff ℝ 1 φ ∧ TauCeti.IsPalaisSmale φ ∧ IsCompl E₁ Z ∧ IsClosed (Z : Set E) ∧
      Module.finrank ℝ E₁ < Module.finrank ℝ Y ∧ 0 < r₁ ∧ r₁ < r₂ ∧ a < b ∧
      (∀ u ∈ Y, ‖u‖ = r₂ → φ u ≤ a) ∧ (∀ u ∈ Z, ‖u‖ = r₁ → b ≤ φ u) ∧
      ∀ u : E, fderiv ℝ φ u ≠ 0 := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 2 - (euclid2P 0 u) ^ 2 + euclid2P 1 u
  have hderiv (u : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ φ u (euclid2E 1) = 1 := by
    have hfd : HasFDerivAt φ (-((2 * euclid2P 0 u) • euclid2P 0) + euclid2P 1) u := by
      convert ((hasFDerivAt_const (2 : ℝ) u).sub (euclid2_hasFDerivAt_proj_sq 0 u)).add
        (euclid2P 1).hasFDerivAt using 1; rw [zero_sub]
    rw [hfd.fderiv]; simp [euclid2_proj_single]
  have hps : TauCeti.IsPalaisSmale φ := fun _ u hu ↦ by
    linarith [ge_of_tendsto' hu.tendsto_norm_fderiv fun n ↦ by
      simpa [hderiv (u n)] using euclid2_abs_apply_le_opNorm (fderiv ℝ φ (u n)) 1]
  have he₀_ne : euclid2E 0 ≠ 0 := fun h0 ↦ by
    have h1 := euclid2_norm_single 0; rw [h0, norm_zero] at h1; norm_num at h1
  refine ⟨φ, ℝ ∙ euclid2E 0, ⊥, ⊤, 1, 2, 0, 3 / 4,
    (contDiff_const.sub ((euclid2P 0).contDiff.pow 2)).add (euclid2P 1).contDiff, hps,
    isCompl_bot_top, isClosed_univ,
    by rw [finrank_bot, finrank_span_singleton he₀_ne]; exact zero_lt_one, zero_lt_one, one_lt_two,
    by norm_num, ?_, ?_, fun u hu ↦ by have h1 := hderiv u; rw [hu] at h1; simp at h1⟩
  · intro u hu hnorm; obtain ⟨h0, h1⟩ := euclid2_mem_span_single hu hnorm
    dsimp only [φ]; rw [h0, h1 1 (by decide)]; norm_num
  · intro u _ hnorm
    have hsum : (euclid2P 0 u) ^ 2 + (euclid2P 1 u) ^ 2 = 1 := by
      have h := euclid2_norm_sq u; rw [hnorm, one_pow] at h; exact h.symm
    dsimp only [φ]; nlinarith [sq_nonneg (euclid2P 1 u + 1 / 2)]

/-- **Sharpness of the strict dimension inequality `Module.finrank ℝ E₁ < Module.finrank ℝ Y`.**
On `EuclideanSpace ℝ (Fin 2)`, the even smooth functional `φ(x, y) = 2 y² - x²` satisfies global
`TauCeti.IsPalaisSmale φ` and the sphere bounds on `Y = E₁ = ℝ e₀` and `Z = ℝ e₁` (where
`finrank ℝ E₁ = finrank ℝ Y = 1`), yet admits no critical point at level `≥ 2`. -/
theorem not_exists_critical_of_bartsch_level_of_finrank_eq :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (φ : E → ℝ) (Y E₁ Z : Submodule ℝ E) (r₁ r₂ a b : ℝ),
      ContDiff ℝ 1 φ ∧ (∀ u, φ (-u) = φ u) ∧ TauCeti.IsPalaisSmale φ ∧
      IsCompl E₁ Z ∧ IsClosed (Z : Set E) ∧ Module.finrank ℝ E₁ = Module.finrank ℝ Y ∧
      0 < r₁ ∧ r₁ < r₂ ∧ a < b ∧ (∀ u ∈ Y, ‖u‖ = r₂ → φ u ≤ a) ∧
      (∀ u ∈ Z, ‖u‖ = r₁ → b ≤ φ u) ∧ ¬ ∃ u : E, b ≤ φ u ∧ fderiv ℝ φ u = 0 := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 2 * (euclid2P 1 u) ^ 2 - (euclid2P 0 u) ^ 2
  have hfd (u : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ φ u = (4 * euclid2P 1 u) • euclid2P 1 - (2 * euclid2P 0 u) • euclid2P 0 := by
    convert (((euclid2_hasFDerivAt_proj_sq 1 u).const_mul (2 : ℝ)).sub
      (euclid2_hasFDerivAt_proj_sq 0 u)).fderiv using 1
    ext v; simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hnorm_bound (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ≤ ‖fderiv ℝ φ u‖ := by
    have hsq {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
    have h0 : |-(2 * euclid2P 0 u)| ≤ ‖fderiv ℝ φ u‖ :=
      (by rw [hfd u]; simp [euclid2_proj_single] : fderiv ℝ φ u (euclid2E 0) = -(2 * euclid2P 0 u))
        ▸ euclid2_abs_apply_le_opNorm (fderiv ℝ φ u) 0
    have h1 : |4 * euclid2P 1 u| ≤ ‖fderiv ℝ φ u‖ :=
      (by rw [hfd u]; simp [euclid2_proj_single] : fderiv ℝ φ u (euclid2E 1) = 4 * euclid2P 1 u)
        ▸ euclid2_abs_apply_le_opNorm (fderiv ℝ φ u) 1
    nlinarith [euclid2_norm_sq u, norm_nonneg u, norm_nonneg (fderiv ℝ φ u), hsq h0, hsq h1]
  have hps : TauCeti.IsPalaisSmale φ := fun _ u hu ↦
    ⟨0, id, strictMono_id, tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu.tendsto_norm_fderiv
        (fun _ ↦ norm_nonneg _) (fun n ↦ hnorm_bound (u n))⟩
  have hcompl : IsCompl (ℝ ∙ euclid2E 0) (ℝ ∙ euclid2E 1) := by
    refine ⟨Submodule.disjoint_def.mpr fun u huY huZ ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr
        ⟨u 0 • euclid2E 0, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
         u 1 • euclid2E 1, Submodule.smul_mem _ _ (Submodule.subset_span rfl), by
          ext i; change euclid2P i (u 0 • euclid2E 0 + u 1 • euclid2E 1) = u i
          fin_cases i <;> simp [euclid2_proj_single]⟩⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp huY
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp huZ
    have hs0 : s = 0 := by simpa [euclid2_proj_single] using congrArg (euclid2P 0) ht.symm
    rw [hs0, zero_smul]
  refine ⟨φ, ℝ ∙ euclid2E 0, ℝ ∙ euclid2E 0, ℝ ∙ euclid2E 1, 1, 2, 0, 2,
    (contDiff_const.mul ((euclid2P 1).contDiff.pow 2)).sub ((euclid2P 0).contDiff.pow 2),
    fun u ↦ by simp [φ], hps, hcompl, Submodule.isClosed_of_finiteDimensional _, rfl, zero_lt_one,
    one_lt_two, zero_lt_two, ?_, ?_, ?_⟩
  · intro u hu hnorm; obtain ⟨h0, h1⟩ := euclid2_mem_span_single hu hnorm
    dsimp only [φ]; rw [h0, h1 1 (by decide)]; norm_num
  · intro u hu hnorm; obtain ⟨h1, h0⟩ := euclid2_mem_span_single hu hnorm
    dsimp only [φ]; rw [h1, h0 0 (by decide)]; norm_num
  · rintro ⟨u, hge, hcrit⟩
    have hu0 : u = 0 := norm_le_zero_iff.mp (by simpa [hcrit] using hnorm_bound u)
    have hge0 : (2 : ℝ) ≤ 0 := by simpa [hu0, φ] using hge
    norm_num at hge0

end Witnesses

end PaperLib.CalculusOfVariations
