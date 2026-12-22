/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.Holder.DomainOperations
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Topology.ConnectedComponents

/-!
# Connected Components and Boundary Partition of Bounded `C^{1,α}` Domains

This module proves that a bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) and its exterior
`(closure Ω)ᶜ` each decompose into finitely many connected components, that every interior
component and every bounded exterior component is itself a connected bounded `C^{1,α}` domain with
frontier contained in `frontier Ω`, and that distinct components on each side have disjoint
frontiers covering `frontier Ω`, all under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.frontier_nonempty_of_isOpen_isBounded`:
  any nonempty bounded
  subset of `ℝⁿ` (`n ≥ 1`) has nonempty frontier.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `finite_connectedComponents_interior_and_compl_closure`:

  finiteness of the sets of connected components of `Ω` and `(closure Ω)ᶜ`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `isBoundedCkHolderDomain_connectedComponent_interior`:

  `C^{1,α}` regularity, restricted measure, and matching outward normal on interior components.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `isBoundedCkHolderDomain_connectedComponent_compl_closure`:

  `C^{1,α}` regularity, restricted measure, and negated outward normal on bounded exterior
  components.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.disjoint_frontier_connectedComponent_interior`:
  disjointness
  and boundary coverage for interior component frontiers.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `disjoint_frontier_connectedComponent_compl_closure`:

  disjointness and boundary coverage for exterior component frontiers.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* G. C. Verchota, *Layer potentials and regularity for the Dirichlet problem for Laplace's equation
  in Lipschitz domains*, J. Funct. Anal. 59 (1984), 572–611.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Metric Set Filter Topology MeasureTheory HolderPotential TauCeti.PDE
open scoped NNReal

/-- Every nonempty bounded subset of `ℝⁿ` (`n ≥ 1`) has nonempty frontier. -/
theorem frontier_nonempty_of_isOpen_isBounded {n : ℕ} (hn : 0 < n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs_ne : s.Nonempty) (hs_bdd : Bornology.IsBounded s) :
    (frontier s).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at h
  rcases h with rfl | rfl
  · exact absurd hs_ne Set.not_nonempty_empty
  · obtain ⟨r, hr⟩ := hs_bdd.subset_ball 0
    let w : EuclideanSpace ℝ (Fin n) := (max r 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
    have hw := mem_ball_zero_iff.mp (hr (mem_univ w))
    have hnorm : ‖w‖ = max r 0 + 1 := by
      simp [w, norm_smul, abs_of_nonneg (by positivity : 0 ≤ max r 0 + 1)]
    linarith [le_max_left r 0]

private lemma frontier_inter_open_eq {X : Type*} [TopologicalSpace X] {A B W : Set X}
    (hW : IsOpen W) (h : A ∩ W = B ∩ W) : frontier A ∩ W = frontier B ∩ W := by
  have hcl_sub (U V : Set X) (hUV : U ∩ W = V ∩ W) : closure U ∩ W ⊆ closure V ∩ W :=
    fun x ⟨hxU, hxW⟩ ↦
      ⟨closure_mono inter_subset_left (by rw [← hUV]; exact hW.closure_inter ⟨hxU, hxW⟩), hxW⟩
  have hcl := Subset.antisymm (hcl_sub A B h) (hcl_sub B A h.symm)
  have hint_sub (U V : Set X) (hUV : U ∩ W = V ∩ W) {x} (hxW : x ∈ W) (hxU : x ∈ interior U) :
      x ∈ interior V := by
    have h1 : x ∈ interior (U ∩ W) := by rw [interior_inter, hW.interior_eq]; exact ⟨hxU, hxW⟩
    rw [hUV, interior_inter] at h1; exact h1.1
  ext x
  exact ⟨fun ⟨⟨hxA, hxAi⟩, hxW⟩ ↦
      ⟨⟨(hcl.subset ⟨hxA, hxW⟩).1, fun hi ↦ hxAi (hint_sub B A h.symm hxW hi)⟩, hxW⟩,
    fun ⟨⟨hxB, hxBi⟩, hxW⟩ ↦
      ⟨⟨(hcl.superset ⟨hxB, hxW⟩).1, fun hi ↦ hxBi (hint_sub A B h hxW hi)⟩, hxW⟩⟩

private lemma frontier_compl_closure_eq {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩc1 : IsC1Domain hn Ω) :
    frontier (closure Ω)ᶜ = frontier Ω := by
  rw [frontier_compl, frontier, closure_closure, hΩc1.interior_closure_eq, frontier,
    hΩc1.isOpen.interior_eq]

private lemma frontier_connectedComponentIn_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {S : Set X} (hS : IsOpen S) (x : X) :
    frontier (connectedComponentIn S x) ⊆ frontier S := fun _ hz ↦
  ⟨closure_mono (connectedComponentIn_subset S x) hz.1,
    fun hi ↦ TauCeti.frontier_connectedComponentIn_subset_compl hS x hz (hS.interior_eq ▸ hi)⟩

private def chartCyl {n : ℕ} (C : BoundaryGraphChart n) (r₀ M : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := C.fromCoord '' boundaryCylinder n r₀ M

private def chartCylSide {n : ℕ} (C : BoundaryGraphChart n) (r₀ M sgn : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  C.fromCoord '' {y ∈ boundaryCylinder n r₀ M |
    0 < sgn * (verticalCoord y - C.profile (tangentialCoord y))}

private lemma mem_chartCyl_iff {n : ℕ} (C : BoundaryGraphChart n) (r₀ M : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ chartCyl C r₀ M ↔ C.toCoord x ∈ boundaryCylinder n r₀ M :=
  ⟨fun ⟨_, hy, hyx⟩ ↦ by rw [← hyx, C.toCoord_fromCoord]; exact hy,
    fun hx ↦ ⟨C.toCoord x, hx, C.fromCoord_toCoord x⟩⟩

private lemma isOpen_chartCyl {n : ℕ} (C : BoundaryGraphChart n) (r₀ M : ℝ) :
    IsOpen (chartCyl C r₀ M) := by
  have htan : Continuous (@tangentialCoord n) := by
    rw [funext tangentialCoord_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))
  have hcyl : IsOpen (boundaryCylinder n r₀ M) := by
    rw [boundaryCylinder_def]
    exact (isOpen_lt (continuous_norm.comp htan) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_verticalCoord n)) continuous_const)
  rw [show chartCyl C r₀ M = C.toCoord ⁻¹' boundaryCylinder n r₀ M from
    Set.ext (mem_chartCyl_iff C r₀ M)]
  exact hcyl.preimage (by
    rw [C.toCoord_def]; exact C.rotation.continuous.comp (continuous_id.sub continuous_const))

private lemma ball_subset_chartCyl {n : ℕ} (C : BoundaryGraphChart n) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) : ball C.center r₀ ⊆ chartCyl C r₀ M := fun x hx ↦
  (mem_chartCyl_iff C r₀ M x).mpr (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hx)

private lemma profile_lipschitz_of_bound {n : ℕ} (C : BoundaryGraphChart n) {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile)
    (hbd : ∀ m ≤ 1, ∀ x : EuclideanSpace ℝ (Fin (n - 1)), ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M) :
    ∀ a b : EuclideanSpace ℝ (Fin (n - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖ := by
  have hL : LipschitzWith M.toNNReal C.profile :=
    lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable (by norm_num)) fun w ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM, ← norm_iteratedFDeriv_one]
      exact hbd 1 le_rfl w
  intro a b; simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM] using hL.dist_le_mul a b

private lemma continuous_euclideanSplitJoin (n : ℕ) : Continuous
    (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ @euclideanSplitJoin n p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ @euclideanSplitJoin n p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i : Fin n ↦ if hi : i.val < n - 1 then p.1 ⟨i.val, hi⟩ else p.2 from
    funext fun p ↦ euclideanSplitJoin_def p.1 p.2]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i.val < n - 1
  · simp only [hi, ↓reduceDIte]
    exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  · simp only [hi, ↓reduceDIte]; exact continuous_snd

private lemma isPathConnected_chartCylSide {n : ℕ} {C : BoundaryGraphChart n}
    {r₀ M sgn : ℝ} (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsPathConnected (chartCylSide C r₀ M sgn) ∧
      C.fromCoord (euclideanSplitJoin 0 (sgn * r₀)) ∈ chartCylSide C r₀ M sgn := by
  have hC_cont : Continuous C.profile := (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun a b ↦
    by simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM] using hlip a b).continuous
  have hsgn_mul : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ boundaryCylinder n r₀ M |
    0 < sgn * (verticalCoord y - C.profile (tangentialCoord y))}
  let p₀ : EuclideanSpace ℝ (Fin n) := euclideanSplitJoin 0 (sgn * r₀)
  have hp₀_mem : p₀ ∈ S := ⟨mem_boundaryCylinder.mpr
    ⟨by simp [p₀, tangentialCoord_euclideanSplitJoin, hr₀],
     by rw [verticalCoord_euclideanSplitJoin hn, abs_mul, habs_sgn, one_mul, abs_of_pos hr₀]
        nlinarith⟩, by
    rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hn, h0, sub_zero,
      ← mul_assoc, hsgn_mul, one_mul]; exact hr₀⟩
  have hprof_bd (z' : EuclideanSpace ℝ (Fin (n - 1))) (hz' : ‖z'‖ < r₀) :
      |C.profile z' + sgn * r₀| ≤ M * r₀ + r₀ := by
    have h1 : |C.profile z'| ≤ M * r₀ := by
      simpa [h0] using (hlip z' 0).trans (mul_le_mul_of_nonneg_left (by simpa using hz'.le) hM)
    have : |sgn * r₀| = r₀ := by rw [abs_mul, habs_sgn, one_mul, abs_of_pos hr₀]
    linarith [abs_add_le (C.profile z') (sgn * r₀)]
  have hS_pc : IsPathConnected S := ⟨p₀, hp₀_mem, fun y hy ↦ by
    rcases hy with ⟨hy_cyl, hy_sgn⟩; rw [mem_boundaryCylinder] at hy_cyl
    let y' := tangentialCoord y; let y_n := verticalCoord y
    let q : EuclideanSpace ℝ (Fin n) := euclideanSplitJoin y' (C.profile y' + sgn * r₀)
    have h1 : JoinedIn S y q := by
      let f₁ : unitInterval → EuclideanSpace ℝ (Fin n) := fun t ↦
        euclideanSplitJoin y' ((1 - (t : ℝ)) * y_n + (t : ℝ) * (C.profile y' + sgn * r₀))
      refine ⟨⟨⟨f₁, (continuous_euclideanSplitJoin n).comp (continuous_const.prodMk
          (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
            (continuous_subtypeVal.mul continuous_const)))⟩,
        by simp [f₁, y', y_n, euclideanSplitJoin_tangentialCoord_verticalCoord],
        by simp [f₁, q]⟩, fun t ↦ ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.property.1; have ht1 : 0 ≤ 1 - (t : ℝ) :=
          sub_nonneg.mpr t.property.2
      change f₁ t ∈ S; dsimp only [f₁]
      refine ⟨mem_boundaryCylinder.mpr
        ⟨by rw [tangentialCoord_euclideanSplitJoin]; exact hy_cyl.1, ?_⟩, ?_⟩
      · rw [verticalCoord_euclideanSplitJoin hn]
        have htri : |(1 - (t : ℝ)) * y_n + (t : ℝ) * (C.profile y' + sgn * r₀)| ≤
            (1 - (t : ℝ)) * |y_n| + (t : ℝ) * (M * r₀ + r₀) := by
          have hle1 := abs_add_le ((1 - (t : ℝ)) * y_n) ((t : ℝ) * (C.profile y' + sgn * r₀))
          rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0] at hle1
          nlinarith [hprof_bd y' hy_cyl.1]
        by_cases ht0' : (t : ℝ) = 0
        · simp [ht0'] at htri ⊢; linarith [hy_cyl.2]
        · have hlt1 := mul_le_mul_of_nonneg_left hy_cyl.2.le ht1
          have hlt2 := mul_lt_mul_of_pos_left (by nlinarith : M * r₀ + r₀ < (2 * M + 2) * r₀)
            (lt_of_le_of_ne ht0 (Ne.symm ht0'))
          linarith
      · rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hn,
          show sgn * ((1 - (t : ℝ)) * y_n + (t : ℝ) * (C.profile y' + sgn * r₀) - C.profile y') =
            (1 - (t : ℝ)) * (sgn * (y_n - C.profile y')) + (t : ℝ) * r₀ by
              linear_combination (t : ℝ) * r₀ * hsgn_mul]
        have hm := lt_min hy_sgn hr₀
        nlinarith [min_le_left (sgn * (y_n - C.profile y')) r₀,
          min_le_right (sgn * (y_n - C.profile y')) r₀]
    have h2 : JoinedIn S q p₀ := by
      let f₂ : unitInterval → EuclideanSpace ℝ (Fin n) := fun t ↦
        euclideanSplitJoin ((1 - (t : ℝ)) • y') (C.profile ((1 - (t : ℝ)) • y') + sgn * r₀)
      have hsm : Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) • y') :=
        (continuous_const.sub continuous_subtypeVal).smul continuous_const
      refine ⟨⟨⟨f₂, (continuous_euclideanSplitJoin n).comp
          (hsm.prodMk ((hC_cont.comp hsm).add continuous_const))⟩,
        by simp [f₂, q], by simp [f₂, p₀, h0]⟩, fun t ↦ ?_⟩
      have hnt : ‖(1 - (t : ℝ)) • y'‖ < r₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
        nlinarith [t.property.1, norm_nonneg y', hy_cyl.1]
      change f₂ t ∈ S; dsimp only [f₂]
      refine ⟨mem_boundaryCylinder.mpr ⟨by rw [tangentialCoord_euclideanSplitJoin]; exact hnt,
        by rw [verticalCoord_euclideanSplitJoin hn]; have := hprof_bd _ hnt; nlinarith⟩,
        by rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hn]
           ring_nf; rw [sq, hsgn_mul, one_mul]; exact hr₀⟩
    exact (h1.trans h2).symm⟩
  exact ⟨hS_pc.image (by
    rw [C.fromCoord_def]; exact continuous_const.add C.rotation.symm.continuous),
    mem_image_of_mem _ hp₀_mem⟩

private lemma chartCyl_inter_eq {n : ℕ} {C : BoundaryGraphChart n} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    Ω ∩ chartCyl C r₀ M = chartCylSide C r₀ M 1 ∧
      (closure Ω)ᶜ ∩ chartCyl C r₀ M = chartCylSide C r₀ M (-1) ∧
      frontier Ω ∩ chartCyl C r₀ M = C.fromCoord '' {y ∈ boundaryCylinder n r₀ M |
        verticalCoord y = C.profile (tangentialCoord y)} := by
  classical
  have hm := (BoundaryGraphChart.matchesCylinder_iff).mp hmatch
  have hcl_iff (x) : x ∈ closure Ω ↔ x ∈ Ω ∨ x ∈ frontier Ω :=
    ⟨fun h ↦ if hx : x ∈ Ω then Or.inl hx else Or.inr ⟨h, by rwa [hΩ_open.interior_eq]⟩,
      fun h ↦ h.elim (fun hx ↦ subset_closure hx) (fun hx ↦ frontier_subset_closure hx)⟩
  have hmem (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
      x ∈ A ∩ chartCyl C r₀ M ↔ C.toCoord x ∈ C.toCoord '' A ∩ boundaryCylinder n r₀ M :=
    ⟨fun ⟨hxA, hxc⟩ ↦ ⟨mem_image_of_mem _ hxA, (mem_chartCyl_iff C r₀ M x).mp hxc⟩,
      fun ⟨hxA, hxc⟩ ↦ ⟨by rw [← C.fromCoord_toCoord x]; exact (C.mem_image_toCoord).mp hxA,
        (mem_chartCyl_iff C r₀ M x).mpr hxc⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x; rw [hmem, hm.1, chartCylSide]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.toCoord x, ⟨h1, by linarith⟩, C.fromCoord_toCoord x⟩,
      fun ⟨y, ⟨h1, h2⟩, hyx⟩ ↦ by rw [← hyx, C.toCoord_fromCoord]; exact ⟨h1, by linarith⟩⟩
  · ext x; rw [mem_inter_iff, mem_chartCyl_iff, chartCylSide]; constructor
    · rintro ⟨hx_ext, hxc⟩
      have h1 : ¬C.profile (tangentialCoord (C.toCoord x)) < verticalCoord (C.toCoord x) :=
        fun h ↦ hx_ext ((hcl_iff x).mpr (Or.inl ((hmem Ω x).mpr (hm.1 ▸ ⟨hxc, h⟩)).1))
      have h2 : verticalCoord (C.toCoord x) ≠ C.profile (tangentialCoord (C.toCoord x)) :=
        fun h ↦ hx_ext ((hcl_iff x).mpr (Or.inr ((hmem (frontier Ω) x).mpr (hm.2 ▸ ⟨hxc, h⟩)).1))
      exact ⟨C.toCoord x, ⟨hxc, by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]⟩,
        C.fromCoord_toCoord x⟩
    · rintro ⟨y, ⟨hyc, hys⟩, rfl⟩
      refine ⟨fun hxcl ↦ ?_, by rwa [C.toCoord_fromCoord]⟩
      rcases (hcl_iff _).mp hxcl with hxΩ | hxf
      · have hy : y ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M :=
          ⟨(C.mem_image_toCoord).mpr hxΩ, hyc⟩; rw [hm.1] at hy; linarith [hy.2]
      · have hy : y ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder n r₀ M :=
          ⟨(C.mem_image_toCoord).mpr hxf, hyc⟩; rw [hm.2] at hy; linarith [hy.2]
  · ext x; rw [hmem, hm.2]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.toCoord x, ⟨h1, h2⟩, C.fromCoord_toCoord x⟩,
      fun ⟨y, ⟨h1, h2⟩, hyx⟩ ↦ by rw [← hyx, C.toCoord_fromCoord]; exact ⟨h1, h2⟩⟩

private lemma chartCyl_sides_pc {n : ℕ} {C : BoundaryGraphChart n} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hΩ_open : IsOpen Ω) (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hbd : ∀ m ≤ 1, ∀ w : EuclideanSpace ℝ (Fin (n - 1)), ‖iteratedFDeriv ℝ m C.profile w‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    IsPathConnected (Ω ∩ chartCyl C r₀ M) ∧
      C.fromCoord (euclideanSplitJoin 0 (1 * r₀)) ∈ Ω ∩ chartCyl C r₀ M ∧
      IsPathConnected ((closure Ω)ᶜ ∩ chartCyl C r₀ M) ∧
      C.fromCoord (euclideanSplitJoin 0 (-1 * r₀)) ∈ (closure Ω)ᶜ ∩ chartCyl C r₀ M := by
  have hlip := profile_lipschitz_of_bound C hM hcd hbd
  have hpc1 := isPathConnected_chartCylSide hn hr₀ hM h0 hlip (Or.inl rfl)
  have hpc2 := isPathConnected_chartCylSide hn hr₀ hM h0 hlip (Or.inr rfl)
  have hinter := chartCyl_inter_eq hΩ_open hmatch
  rw [← hinter.1] at hpc1; rw [← hinter.2.1] at hpc2; exact ⟨hpc1.1, hpc1.2, hpc2.1, hpc2.2⟩

private lemma component_inter_eq_of_meet {n : ℕ}
    {S W : Set (EuclideanSpace ℝ (Fin n))} (hW_open : IsOpen W)
    (hSW_pc : IsPathConnected (S ∩ W)) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ S ∩ W)
    {x : EuclideanSpace ℝ (Fin n)} (hmeet : (connectedComponentIn S x ∩ W).Nonempty) :
    S ∩ W ⊆ connectedComponentIn S x ∧ connectedComponentIn S x = connectedComponentIn S p₀ ∧
      connectedComponentIn S x ∩ W = S ∩ W ∧
      frontier (connectedComponentIn S x) ∩ W = frontier S ∩ W := by
  obtain ⟨q, hqV, hqW⟩ := hmeet
  have hsub : S ∩ W ⊆ connectedComponentIn S x := by
    rw [connectedComponentIn_eq hqV]
    exact hSW_pc.isConnected.isPreconnected.subset_connectedComponentIn
      ⟨connectedComponentIn_subset S x hqV, hqW⟩ inter_subset_left
  have hinter : connectedComponentIn S x ∩ W = S ∩ W := Subset.antisymm
    (inter_subset_inter_left W (connectedComponentIn_subset S x))
    (subset_inter hsub inter_subset_right)
  exact ⟨hsub, connectedComponentIn_eq (hsub hp₀), hinter, frontier_inter_open_eq hW_open hinter⟩

private lemma chartCyl_meet_of_mem_frontier {n : ℕ} {r₀ M : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {C : BoundaryGraphChart n}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) {x w : EuclideanSpace ℝ (Fin n)}
    (hw_ball : w ∈ ball C.center r₀) (hwS : w ∈ frontier (connectedComponentIn S x)) :
    (connectedComponentIn S x ∩ chartCyl C r₀ M).Nonempty :=
  inter_comm _ _ ▸ _root_.mem_closure_iff.mp hwS.1 _ (isOpen_chartCyl C r₀ M)
    (ball_subset_chartCyl C hr₀ hM hw_ball)

private lemma component_of_boundaryChart {n : ℕ} {r₀ M : ℝ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hS_front : frontier S = frontier Ω)
    {C : BoundaryGraphChart n} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hSW_pc : IsPathConnected (S ∩ chartCyl C r₀ M))
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ S ∩ chartCyl C r₀ M) :
    (∀ {x₁ x₂ z}, z ∈ ball C.center r₀ → z ∈ frontier (connectedComponentIn S x₁) →
      z ∈ frontier (connectedComponentIn S x₂) →
      connectedComponentIn S x₁ = connectedComponentIn S x₂) ∧
    (∀ {x w}, w ∈ ball C.center r₀ → w ∈ frontier (connectedComponentIn S x) →
      connectedComponentIn S x = connectedComponentIn S p₀) ∧
    (C.center ∈ frontier Ω → C.center ∈ frontier (connectedComponentIn S p₀)) := by
  have hinter (x) (hx : (connectedComponentIn S x ∩ chartCyl C r₀ M).Nonempty) :=
    component_inter_eq_of_meet (isOpen_chartCyl C r₀ M) hSW_pc hp₀ hx
  refine ⟨fun {x₁ x₂ z} hz h₁ h₂ ↦
      (hinter x₁ (chartCyl_meet_of_mem_frontier hr₀ hM hz h₁)).2.1.trans
        (hinter x₂ (chartCyl_meet_of_mem_frontier hr₀ hM hz h₂)).2.1.symm,
    fun {x w} hw hwS ↦ (hinter x (chartCyl_meet_of_mem_frontier hr₀ hM hw hwS)).2.1, fun hzΩ ↦ ?_⟩
  have hf := (hinter p₀ ⟨p₀, mem_connectedComponentIn hp₀.1, hp₀.2⟩).2.2.2; rw [hS_front] at hf
  exact (hf ▸ ⟨hzΩ, ball_subset_chartCyl C hr₀ hM (mem_ball_self hr₀)⟩ :
    C.center ∈ frontier (connectedComponentIn S p₀) ∩ chartCyl C r₀ M).1

private def negateChart {n : ℕ} (C : BoundaryGraphChart n) : BoundaryGraphChart n where
  center := C.center
  rotation := C.rotation.trans (LinearIsometryEquiv.neg ℝ)
  profile := fun y' ↦ -C.profile (-y')

private lemma tangentialCoord_neg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (-y) = -tangentialCoord y := by ext i; simp [tangentialCoord_apply]

private lemma verticalCoord_neg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (-y) = -verticalCoord y := by
  by_cases hn : 0 < n <;> simp [verticalCoord_def, hn]

private lemma fderiv_negChart_profile {n : ℕ} (C : BoundaryGraphChart n)
    (hcd : ContDiff ℝ 1 C.profile) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    fderiv ℝ (negateChart C).profile y' = fderiv ℝ C.profile (-y') := by
  have hd := (hcd.differentiable (by norm_num) (-y')).hasFDerivAt
  have h : HasFDerivAt (negateChart C).profile
      (-(fderiv ℝ C.profile (-y')).comp (-ContinuousLinearMap.id ℝ _)) y' :=
    (hd.comp y' (hasFDerivAt_id y').neg).neg
  rw [h.fderiv]; ext v; simp

private lemma negateChart_props {n : ℕ} {γ M : ℝ} (C : BoundaryGraphChart n)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hbd : ∀ m ≤ 1, ∀ x : EuclideanSpace ℝ (Fin (n - 1)), ‖iteratedFDeriv ℝ m C.profile x‖ ≤ M)
    (hhol : 0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (n - 1)),
      ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖ ≤ M * ‖a - b‖ ^ γ) :
    (negateChart C).center = C.center ∧ (negateChart C).profile 0 = 0 ∧
      ContDiff ℝ 1 (negateChart C).profile ∧
      (∀ m ≤ 1, ∀ x : EuclideanSpace ℝ (Fin (n - 1)),
        ‖iteratedFDeriv ℝ m (negateChart C).profile x‖ ≤ M) ∧
      (0 < γ → ∀ a b : EuclideanSpace ℝ (Fin (n - 1)),
        ‖iteratedFDeriv ℝ 1 (negateChart C).profile a -
          iteratedFDeriv ℝ 1 (negateChart C).profile b‖ ≤ M * ‖a - b‖ ^ γ) := by
  have hif1 (w : EuclideanSpace ℝ (Fin (n - 1))) :
      iteratedFDeriv ℝ 1 (negateChart C).profile w = iteratedFDeriv ℝ 1 C.profile (-w) := by
    ext m; rw [iteratedFDeriv_one_apply, fderiv_negChart_profile C hcd w, iteratedFDeriv_one_apply]
  refine ⟨rfl, by simp [negateChart, h0], (hcd.comp contDiff_neg).neg, fun m hm x ↦ ?_,
    fun hγ a b ↦ ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simpa [negateChart, norm_iteratedFDeriv_zero] using hbd 0 (Nat.zero_le 1) (-x)
    · rw [norm_iteratedFDeriv_one, fderiv_negChart_profile C hcd x, ← norm_iteratedFDeriv_one]
      exact hbd 1 le_rfl (-x)
  · rw [hif1 a, hif1 b, show a - b = -((-a) - (-b)) by abel, norm_neg]; exact hhol hγ (-a) (-b)

private lemma negateChart_matchesCylinder {n : ℕ} (C : BoundaryGraphChart n) {r₀ M : ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    (hU_inter : U ∩ chartCyl C r₀ M = (closure Ω)ᶜ ∩ chartCyl C r₀ M)
    (hU_front : frontier U ∩ chartCyl C r₀ M = frontier Ω ∩ chartCyl C r₀ M) :
    (negateChart C).MatchesCylinder r₀ M U := by
  have hfrom (y : EuclideanSpace ℝ (Fin n)) : (negateChart C).fromCoord y = C.fromCoord (-y) := by
    rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply]; rfl
  have hcyl (y : EuclideanSpace ℝ (Fin n)) :
      y ∈ boundaryCylinder n r₀ M ↔ -y ∈ boundaryCylinder n r₀ M := by
    simp [mem_boundaryCylinder, tangentialCoord_neg, verticalCoord_neg]
  have hbridge (A : Set (EuclideanSpace ℝ (Fin n))) (P : EuclideanSpace ℝ (Fin n) → Prop)
      (hAP : A ∩ chartCyl C r₀ M = C.fromCoord '' {w ∈ boundaryCylinder n r₀ M | P w}) :
      (negateChart C).toCoord '' A ∩ boundaryCylinder n r₀ M =
        {y | y ∈ boundaryCylinder n r₀ M ∧ P (-y)} := by
    ext y; rw [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, hfrom, mem_ofPred_eq]
    refine ⟨fun ⟨hyA, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hP⟩ ↦ ⟨?_, hyc⟩⟩
    · rcases (hAP ▸ ⟨hyA, (mem_chartCyl_iff C r₀ M _).mpr
        (by rw [C.toCoord_fromCoord]; exact (hcyl y).mp hyc)⟩ :
        C.fromCoord (-y) ∈ C.fromCoord '' {w ∈ boundaryCylinder n r₀ M | P w}) with
        ⟨w, ⟨_, hPw⟩, hweq⟩
      have := congr_arg C.toCoord hweq; rw [C.toCoord_fromCoord, C.toCoord_fromCoord] at this
      exact this ▸ hPw
    · have hmem : C.fromCoord (-y) ∈ A ∩ chartCyl C r₀ M := by
        rw [hAP]; exact ⟨-y, ⟨(hcyl y).mp hyc, hP⟩, rfl⟩
      exact hmem.1
  have hinter := chartCyl_inter_eq hΩ_open hmatch
  rw [BoundaryGraphChart.matchesCylinder_iff]
  refine ⟨(hbridge U _ (hU_inter.trans hinter.2.1)).trans ?_,
      (hbridge (frontier U) _ (hU_front.trans hinter.2.2)).trans ?_⟩ <;>
    (ext y; simp only [mem_ofPred_eq, tangentialCoord_neg, verticalCoord_neg, negateChart]
     exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma unitOutwardNormal_negateChart_zero {n : ℕ} (C : BoundaryGraphChart n)
    (hcd : ContDiff ℝ 1 C.profile) :
    (negateChart C).unitOutwardNormal 0 = -C.unitOutwardNormal 0 := by
  have hgrad : gradient (negateChart C).profile 0 = gradient C.profile 0 := by
    have hfd := fderiv_negChart_profile C hcd 0; rw [neg_zero] at hfd
    have hd : HasFDerivAt (negateChart C).profile (fderiv ℝ C.profile 0) 0 :=
      hfd ▸ ((hcd.comp contDiff_neg).neg.differentiable (by norm_num) 0).hasFDerivAt
    exact hd.hasGradientAt.gradient.trans
      (hcd.differentiable (by norm_num) 0).hasFDerivAt.hasGradientAt.gradient.symm
  have hinw : (negateChart C).inwardNormal 0 = -C.inwardNormal 0 := by
    rw [BoundaryGraphChart.inwardNormal_apply, BoundaryGraphChart.inwardNormal_apply, hgrad]
    exact map_neg C.rotation.symm (euclideanSplitJoin (-gradient C.profile 0) 1)
  rw [BoundaryGraphChart.unitOutwardNormal_apply, BoundaryGraphChart.unitOutwardNormal_apply,
    hinw, norm_neg, smul_neg, neg_neg]

private lemma graphPoint_zero_eq {n : ℕ} (C : BoundaryGraphChart n)
    (h0 : C.profile 0 = 0) : C.graphPoint 0 = C.center := by
  rw [BoundaryGraphChart.graphPoint_apply, h0]
  have hz : euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin (n - 1))) 0 = 0 := by
    ext i; rw [euclideanSplitJoin_apply]; split_ifs <;> rfl
  rw [hz, C.fromCoord_apply, map_zero, add_zero]

private lemma chart_matches_connectedComponent_interior {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hΩ_open : IsOpen Ω) {C : BoundaryGraphChart n} (h0 : C.profile 0 = 0)
    (hcd : ContDiff ℝ 1 C.profile)
    (hbd : ∀ m ≤ 1, ∀ w : EuclideanSpace ℝ (Fin (n - 1)), ‖iteratedFDeriv ℝ m C.profile w‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hzV : C.center ∈ frontier (connectedComponentIn Ω x)) :
    C.MatchesCylinder r₀ M (connectedComponentIn Ω x) := by
  have hpc := chartCyl_sides_pc hn hr₀ hM hΩ_open h0 hcd hbd hmatch
  have hVi := (component_inter_eq_of_meet (isOpen_chartCyl C r₀ M) hpc.1 hpc.2.1
    (chartCyl_meet_of_mem_frontier hr₀ hM (mem_ball_self hr₀) hzV)).2.2.1
  have himg (A : Set (EuclideanSpace ℝ (Fin n))) :
      C.toCoord '' A ∩ boundaryCylinder n r₀ M = C.toCoord '' (A ∩ chartCyl C r₀ M) := by
    ext w; simp only [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, mem_chartCyl_iff,
      C.toCoord_fromCoord]
  rw [BoundaryGraphChart.matchesCylinder_iff, himg, hVi, ← himg Ω, himg (frontier _),
    frontier_inter_open_eq (isOpen_chartCyl C r₀ M) hVi, ← himg]
  exact (BoundaryGraphChart.matchesCylinder_iff).mp hmatch

private lemma negateChart_matches_connectedComponent_compl_closure {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hΩc1 : IsC1Domain hn Ω) {C : BoundaryGraphChart n} (h0 : C.profile 0 = 0)
    (hcd : ContDiff ℝ 1 C.profile)
    (hbd : ∀ m ≤ 1, ∀ w : EuclideanSpace ℝ (Fin (n - 1)), ‖iteratedFDeriv ℝ m C.profile w‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hzU : C.center ∈ frontier (connectedComponentIn (closure Ω)ᶜ x)) :
    (negateChart C).MatchesCylinder r₀ M (connectedComponentIn (closure Ω)ᶜ x) := by
  have hpc := chartCyl_sides_pc hn hr₀ hM hΩc1.isOpen h0 hcd hbd hmatch
  have hres := component_inter_eq_of_meet (isOpen_chartCyl C r₀ M) hpc.2.2.1 hpc.2.2.2
    (chartCyl_meet_of_mem_frontier hr₀ hM (mem_ball_self hr₀) hzU)
  exact negateChart_matchesCylinder C hΩc1.isOpen hmatch hres.2.2.1
    (by rw [hres.2.2.2, frontier_compl_closure_eq hn hΩc1])

/-- A bounded `C^{1,α}` domain `Ω` and its exterior `(closure Ω)ᶜ` each have finitely many
connected components. -/
theorem finite_connectedComponents_interior_and_compl_closure {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    Finite { V : Set (EuclideanSpace ℝ (Fin n)) // ∃ x ∈ Ω, V = connectedComponentIn Ω x } ∧
      Finite { U : Set (EuclideanSpace ℝ (Fin n)) //
        ∃ x ∈ (closure Ω)ᶜ, U = connectedComponentIn (closure Ω)ᶜ x } := by
  classical
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  obtain ⟨_, hbdd, _, r₀, M, hck⟩ := isBoundedCkHolderDomain_iff.mp hΩ
  obtain ⟨_, _, _, _, hr₀, hM, hΩ_open, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  obtain ⟨t, ht_mem, ht_cov⟩ := hΩc1.isCompact_frontier.elim_nhds_subcover
    (fun z ↦ ball z r₀) (fun z _ ↦ ball_mem_nhds z hr₀)
  let p (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) := if hz : z ∈ frontier Ω then
    (Classical.choose (hcharts z hz)).fromCoord (euclideanSplitJoin 0 (s * r₀)) else 0
  have hpc_of (z) (hz : z ∈ frontier Ω) := let hsp := Classical.choose_spec (hcharts z hz)
    chartCyl_sides_pc hn₀ hr₀ hM.le hΩ_open hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.2
  have h_bdd_mem {S : Set (EuclideanSpace ℝ (Fin n))} (hS_open : IsOpen S)
      (hS_front : frontier S = frontier Ω) (pS : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n))
      (hside : ∀ z (hz : z ∈ frontier Ω),
        IsPathConnected (S ∩ chartCyl (Classical.choose (hcharts z hz)) r₀ M) ∧
          pS z ∈ S ∩ chartCyl (Classical.choose (hcharts z hz)) r₀ M)
      {x} (hx : x ∈ S) (hUb : Bornology.IsBounded (connectedComponentIn S x)) :
      ∃ z ∈ t, connectedComponentIn S x = connectedComponentIn S (pS z) := by
    obtain ⟨w, hw⟩ := frontier_nonempty_of_isOpen_isBounded hn₀ ⟨x, mem_connectedComponentIn hx⟩ hUb
    obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp
      (ht_cov (hS_front ▸ frontier_connectedComponentIn_subset hS_open x hw))
    have hz := ht_mem z hzt
    exact ⟨z, hzt, (component_of_boundaryChart hS_front hr₀ hM.le (hside z hz).1
      (hside z hz).2).2.1 (by rwa [(Classical.choose_spec (hcharts z hz)).1]) hw⟩
  have hS_int : ({ V : Set (EuclideanSpace ℝ (Fin n)) |
      ∃ x ∈ Ω, V = connectedComponentIn Ω x }).Finite := by
    refine (t.image fun z ↦ connectedComponentIn Ω (p 1 z)).finite_toSet.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hzt, heq⟩ := h_bdd_mem hΩ_open rfl (p 1)
      (fun z hz ↦ by simp only [p, hz, ↓reduceDIte]; exact ⟨(hpc_of z hz).1, (hpc_of z hz).2.1⟩)
      hx (hbdd.subset (connectedComponentIn_subset _ _))
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hzt, heq.symm⟩)
  obtain ⟨R, _, hclR⟩ := exists_ball_containing_closure hbdd
  have hpc_ext := TauCeti.isPathConnected_compl_closedBall (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hΩ.two_le_dim) (0 : EuclideanSpace ℝ (Fin n)) R
  obtain ⟨y₀, hy₀⟩ := hpc_ext.nonempty
  have hS_ext : ({ U : Set (EuclideanSpace ℝ (Fin n)) |
      ∃ x ∈ (closure Ω)ᶜ, U = connectedComponentIn (closure Ω)ᶜ x }).Finite := by
    refine (insert (connectedComponentIn (closure Ω)ᶜ y₀)
      (t.image fun z ↦ connectedComponentIn (closure Ω)ᶜ (p (-1) z))).finite_toSet.subset ?_
    rintro U ⟨x, hx, rfl⟩
    by_cases hUb : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x)
    · obtain ⟨z, hzt, heq⟩ := h_bdd_mem isClosed_closure.isOpen_compl
        (frontier_compl_closure_eq hn₀ hΩc1) (p (-1)) (fun z hz ↦ by
          simp only [p, hz, ↓reduceDIte]; exact (hpc_of z hz).2.2) hx hUb
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hzt, heq.symm⟩))
    · obtain ⟨q, hqU, hqCB⟩ : ∃ q ∈ connectedComponentIn (closure Ω)ᶜ x, q ∉ closedBall 0 R := by
        by_contra h; push Not at h; exact hUb (isBounded_closedBall.subset h)
      have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ (closure Ω)ᶜ :=
        fun _ hw hcl ↦ hw (ball_subset_closedBall (hclR hcl))
      have hy₀U : y₀ ∈ connectedComponentIn (closure Ω)ᶜ x := by
        rw [connectedComponentIn_eq hqU]
        exact hpc_ext.isConnected.isPreconnected.subset_connectedComponentIn hqCB hsub hy₀
      rw [connectedComponentIn_eq hy₀U]
      exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  exact ⟨hS_int.to_subtype, hS_ext.to_subtype⟩

/-- Every connected component `V` of a bounded `C^{1,α}` domain `Ω` is itself a connected bounded
`C^{1,α}` domain with `frontier V ⊆ frontier Ω`, agreeing on outward normal and surface measure
with `Ω`. -/
theorem isBoundedCkHolderDomain_connectedComponent_interior {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    let hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
    let V := connectedComponentIn Ω x
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) V ∧
      IsPreconnected V ∧ frontier V ⊆ frontier Ω ∧
      (∀ y ∈ frontier V, TauCeti.PDE.c1OutwardNormal hn₀ V y =
        TauCeti.PDE.c1OutwardNormal hn₀ Ω y) ∧
      TauCeti.PDE.euclideanSurfaceMeasure V =
        (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict (frontier V) := by
  intro hn₀ V
  obtain ⟨hdim, hbdd, _, r₀, M, hck⟩ := isBoundedCkHolderDomain_iff.mp hΩ
  obtain ⟨_, _, hα₀, hα₁, hr₀, hM, hΩ_open, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hV_front : frontier V ⊆ frontier Ω := frontier_connectedComponentIn_subset hΩ_open x
  have hV_dom : IsBoundedCkHolderDomain 1 (α : ℝ) V := isBoundedCkHolderDomain_iff.mpr
    ⟨hdim, hbdd.subset (connectedComponentIn_subset Ω x), ⟨x, mem_connectedComponentIn hx⟩,
      r₀, M, hasCkHolderBoundary_iff.mpr ⟨hn₀, le_rfl, hα₀, hα₁, hr₀, hM,
        hΩ_open.connectedComponentIn,
        fun z hzV ↦ let ⟨C, hCz, h0, hcd, hbd, hhol, hm⟩ := hcharts z (hV_front hzV)
          ⟨C, hCz, h0, hcd, hbd, hhol, chart_matches_connectedComponent_interior
            hn₀ hr₀ hM.le hΩ_open h0 hcd hbd hm (hCz ▸ hzV)⟩⟩⟩
  refine ⟨hV_dom, isPreconnected_connectedComponentIn, hV_front, fun y hyV ↦ ?_, by
    rw [euclideanSurfaceMeasure_def, euclideanSurfaceMeasure_def,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_eq_left.mpr hV_front]⟩
  obtain ⟨C, hCy, h0, hcd, hbd, _, hm⟩ := hcharts y (hV_front hyV)
  have hgp : C.graphPoint 0 = y := (graphPoint_zero_eq C h0).trans hCy
  rw [← hgp, c1OutwardNormal_graphPoint_eq hV_dom hr₀ hM.le hcd
      (chart_matches_connectedComponent_interior hn₀ hr₀ hM.le hΩ_open h0 hcd hbd hm (hCy ▸ hyV))
      (by rw [hgp, hCy]; exact mem_ball_self hr₀),
    c1OutwardNormal_graphPoint_eq hΩ hr₀ hM.le hcd hm
      (by rw [hgp, hCy]; exact mem_ball_self hr₀)]

/-- Every bounded connected component `U` of `(closure Ω)ᶜ` for a bounded `C^{1,α}` domain `Ω` is
a connected bounded `C^{1,α}` domain with `frontier U ⊆ frontier Ω`, negated outward normal, and
restricted surface measure. -/
theorem isBoundedCkHolderDomain_connectedComponent_compl_closure {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closure Ω)ᶜ)
    (hU_bdd : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x)) :
    let hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
    let U := connectedComponentIn (closure Ω)ᶜ x
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) U ∧
      IsPreconnected U ∧ frontier U ⊆ frontier Ω ∧
      (∀ y ∈ frontier U, TauCeti.PDE.c1OutwardNormal hn₀ U y =
        -TauCeti.PDE.c1OutwardNormal hn₀ Ω y) ∧
      TauCeti.PDE.euclideanSurfaceMeasure U =
        (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict (frontier U) := by
  intro hn₀ U
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨hdim, _, _, r₀, M, hck⟩ := isBoundedCkHolderDomain_iff.mp hΩ
  obtain ⟨_, _, hα₀, hα₁, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hU_front : frontier U ⊆ frontier Ω := frontier_compl_closure_eq hn₀ hΩc1 ▸
    frontier_connectedComponentIn_subset isClosed_closure.isOpen_compl x
  have hU_dom : IsBoundedCkHolderDomain 1 (α : ℝ) U := isBoundedCkHolderDomain_iff.mpr
    ⟨hdim, hU_bdd, ⟨x, mem_connectedComponentIn hx⟩, r₀, M, hasCkHolderBoundary_iff.mpr
      ⟨hn₀, le_rfl, hα₀, hα₁, hr₀, hM, isClosed_closure.isOpen_compl.connectedComponentIn,
        fun z hzU ↦ let ⟨C, hCz, h0, hcd, hbd, hhol, hm⟩ := hcharts z (hU_front hzU)
          let hnp := negateChart_props C h0 hcd hbd hhol
          ⟨negateChart C, hnp.1.trans hCz, hnp.2.1, hnp.2.2.1, hnp.2.2.2.1, hnp.2.2.2.2,
            negateChart_matches_connectedComponent_compl_closure hn₀ hr₀ hM.le hΩc1 h0 hcd hbd
              hm (hCz ▸ hzU)⟩⟩⟩
  refine ⟨hU_dom, isPreconnected_connectedComponentIn, hU_front, fun y hyU ↦ ?_, by
    rw [euclideanSurfaceMeasure_def, euclideanSurfaceMeasure_def,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_eq_left.mpr hU_front]⟩
  obtain ⟨C, hCy, h0, hcd, hbd, hhol, hm⟩ := hcharts y (hU_front hyU)
  have hnp := negateChart_props C h0 hcd hbd hhol
  have hgp : C.graphPoint 0 = y := (graphPoint_zero_eq C h0).trans hCy
  have hgp' : (negateChart C).graphPoint 0 = y :=
    (graphPoint_zero_eq (negateChart C) hnp.2.1).trans hCy
  rw [← hgp', c1OutwardNormal_graphPoint_eq hU_dom hr₀ hM.le hnp.2.2.1
      (negateChart_matches_connectedComponent_compl_closure hn₀ hr₀ hM.le hΩc1 h0 hcd hbd hm
        (hCy ▸ hyU)) (by rw [hgp', hnp.1, hCy]; exact mem_ball_self hr₀), hgp', ← hgp,
    c1OutwardNormal_graphPoint_eq hΩ hr₀ hM.le hcd hm
      (by rw [hgp, hCy]; exact mem_ball_self hr₀), unitOutwardNormal_negateChart_zero C hcd]

private lemma disjoint_frontier_connectedComponent_aux {n : ℕ} {α : ℝ≥0}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hS_open : IsOpen S) (hS_front : frontier S = frontier Ω)
    (hside : ∀ {r₀ M : ℝ} {C : BoundaryGraphChart n}, 0 < r₀ → 0 ≤ M → C.profile 0 = 0 →
      ContDiff ℝ 1 C.profile → (∀ m ≤ 1, ∀ w, ‖iteratedFDeriv ℝ m C.profile w‖ ≤ M) →
      C.MatchesCylinder r₀ M Ω →
      ∃ p₀ ∈ S ∩ chartCyl C r₀ M, IsPathConnected (S ∩ chartCyl C r₀ M)) :
    (∀ {x₁ x₂ : EuclideanSpace ℝ (Fin n)}, x₁ ∈ S → x₂ ∈ S →
      connectedComponentIn S x₁ ≠ connectedComponentIn S x₂ →
      Disjoint (frontier (connectedComponentIn S x₁)) (frontier (connectedComponentIn S x₂))) ∧
      (∀ z ∈ frontier Ω, ∃ x ∈ S, z ∈ frontier (connectedComponentIn S x)) := by
  obtain ⟨_, _, _, r₀, M, hck⟩ := isBoundedCkHolderDomain_iff.mp hΩ
  obtain ⟨_, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  refine ⟨fun {x₁ x₂} _ _ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_, fun z hz ↦ ?_⟩
  · obtain ⟨C, hCz, h0, hcd, hbd, _, hm⟩ :=
      hcharts z (hS_front ▸ frontier_connectedComponentIn_subset hS_open x₁ hz₁)
    obtain ⟨p₀, hp₀, hpc⟩ := hside hr₀ hM.le h0 hcd hbd hm
    exact (component_of_boundaryChart hS_front hr₀ hM.le hpc hp₀).1
      (hCz ▸ mem_ball_self hr₀) hz₁ hz₂
  · obtain ⟨C, hCz, h0, hcd, hbd, _, hm⟩ := hcharts z hz
    obtain ⟨p₀, hp₀, hpc⟩ := hside hr₀ hM.le h0 hcd hbd hm
    exact ⟨p₀, hp₀.1, hCz ▸ (component_of_boundaryChart hS_front hr₀ hM.le hpc hp₀).2.2
      (hCz.symm ▸ hz)⟩

/-- Distinct connected components of a bounded `C^{1,α}` domain `Ω` have disjoint frontiers, and
every boundary point lies in the frontier of some component. -/
theorem disjoint_frontier_connectedComponent_interior {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (∀ {x₁ x₂ : EuclideanSpace ℝ (Fin n)}, x₁ ∈ Ω → x₂ ∈ Ω →
      connectedComponentIn Ω x₁ ≠ connectedComponentIn Ω x₂ →
      Disjoint (frontier (connectedComponentIn Ω x₁)) (frontier (connectedComponentIn Ω x₂))) ∧
      (∀ z ∈ frontier Ω, ∃ x ∈ Ω, z ∈ frontier (connectedComponentIn Ω x)) :=
  disjoint_frontier_connectedComponent_aux hΩ hΩ.isOpen rfl fun hr₀ hM h0 hcd hbd hm ↦
    let h := chartCyl_sides_pc (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
      hr₀ hM hΩ.isOpen h0 hcd hbd hm; ⟨_, h.2.1, h.1⟩

/-- Distinct connected components of `(closure Ω)ᶜ` for a bounded `C^{1,α}` domain `Ω` have
disjoint frontiers, and every boundary point lies in the frontier of some component. -/
theorem disjoint_frontier_connectedComponent_compl_closure {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (∀ {x₁ x₂ : EuclideanSpace ℝ (Fin n)}, x₁ ∈ (closure Ω)ᶜ → x₂ ∈ (closure Ω)ᶜ →
      connectedComponentIn (closure Ω)ᶜ x₁ ≠ connectedComponentIn (closure Ω)ᶜ x₂ →
      Disjoint (frontier (connectedComponentIn (closure Ω)ᶜ x₁))
        (frontier (connectedComponentIn (closure Ω)ᶜ x₂))) ∧
      (∀ z ∈ frontier Ω, ∃ x ∈ (closure Ω)ᶜ,
        z ∈ frontier (connectedComponentIn (closure Ω)ᶜ x)) :=
  let hn₀ := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  disjoint_frontier_connectedComponent_aux hΩ isClosed_closure.isOpen_compl
    (frontier_compl_closure_eq hn₀ (isC1Domain_of_isBoundedCkHolderDomain hΩ))
    fun hr₀ hM h0 hcd hbd hm ↦
      let h := chartCyl_sides_pc hn₀ hr₀ hM hΩ.isOpen h0 hcd hbd hm; ⟨_, h.2.2.2, h.2.2.1⟩

/-! ### Non-Vacuity Witness on the Unit Ball and Annulus in `ℝ³` -/

example :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let Sh := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \ closure B
    let α : ℝ≥0 := ⟨2⁻¹, by norm_num⟩
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
      (frontier B).Nonempty ∧
      (Finite { V : Set (EuclideanSpace ℝ (Fin 3)) // ∃ x ∈ B, V = connectedComponentIn B x } ∧
        Finite { U : Set (EuclideanSpace ℝ (Fin 3)) //
          ∃ x ∈ (closure B)ᶜ, U = connectedComponentIn (closure B)ᶜ x }) ∧
      TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (connectedComponentIn B 0) ∧
      TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (connectedComponentIn (closure Sh)ᶜ 0) := by
  intro B Sh α
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 2⁻¹; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (2⁻¹ : ℝ) < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    isBoundedCkHolderDomain_ball (by norm_num) le_rfl hα₀.le hα₁.le one_pos 0
  have hB2 : IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) :=
    isBoundedCkHolderDomain_ball (by norm_num) le_rfl hα₀.le hα₁.le two_pos 0
  have hcl : closure B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [closure_ball _ one_ne_zero]; exact closedBall_subset_ball one_lt_two
  have hSh : IsBoundedCkHolderDomain 1 (α : ℝ) Sh :=
    isBoundedCkHolderDomain_sdiff_closure hB2 hB hcl
  have hcl_Sh : closure Sh = closedBall 0 2 \ B := by
    simpa [Sh, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) two_ne_zero] using
      closure_sdiff_closure_of_isC1Domain (isC1Domain_ball (by norm_num) 0 two_pos)
        (isC1Domain_of_isBoundedCkHolderDomain hB) hcl
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (closure Sh)ᶜ := by
    rw [hcl_Sh, mem_compl_iff]; exact fun h ↦ h.2 (mem_ball_self one_pos)
  have hU_sub : connectedComponentIn (closure Sh)ᶜ 0 ⊆ B := by
    have hcov : connectedComponentIn (closure Sh)ᶜ 0 ⊆ B ∪ (closedBall 0 2)ᶜ :=
      (connectedComponentIn_subset _ _).trans fun x hx ↦ by
        rw [hcl_Sh, mem_compl_iff] at hx
        exact or_iff_not_imp_left.mpr fun hxB hcb ↦ hx ⟨hcb, hxB⟩
    have hdisj : Disjoint B (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)ᶜ :=
      disjoint_compl_right.mono_left (ball_subset_closedBall.trans (closedBall_subset_closedBall
        one_le_two))
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl hdisj hcov
      ⟨0, mem_connectedComponentIn h0_mem, mem_ball_self one_pos⟩
  exact ⟨hB, frontier_nonempty_of_isOpen_isBounded (by norm_num) hB.nonempty hB.isBounded,
    finite_connectedComponents_interior_and_compl_closure hB,
    (isBoundedCkHolderDomain_connectedComponent_interior hB (mem_ball_self one_pos)).1,
    (isBoundedCkHolderDomain_connectedComponent_compl_closure hSh h0_mem
      (hB.isBounded.subset hU_sub)).1⟩

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
