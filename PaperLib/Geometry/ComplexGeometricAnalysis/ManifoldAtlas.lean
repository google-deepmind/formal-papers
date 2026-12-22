/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.Holder.Localization
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCoordinates

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Topology.MetricSpace.Holder

/-!
# Finite Smooth Atlases and Chart Transfer on Compact Manifolds

This module provides the geometric atlas and localization machinery underlying global `C^{k,α}`
Banach spaces on compact smooth manifolds without boundary:

1. **Euclidean / Hölder utilities**: Lipschitz bounds for `C¹` maps on compact subsets of open
   sets, zero-extension smoothness, and the linear isometry equivalence `c0HolderEquiv` between
   `CkHolderSpace 0 α E F` and `HolderSpace α E F`.
2. **Finite smooth atlas with partition of unity** (`ManifoldAtlas`, `exists_manifoldAtlas`):
   finitely many coordinate balls of radius `r_i` whose tripled closed balls lie in the chart
   target, together with a smooth partition of unity supported in those coordinate balls.
3. **Chart transfer operator** (`chartTransferCLM`): bounded `0`-th order transfer of supported
   `HolderSpace` functions between overlapping charts, avoiding higher-order transition chain rules
   for linear differential operators.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold NNReal

namespace TauCeti.Manifold

/-! ### Part 1: Euclidean Hölder and Lipschitz Utilities -/

section EuclideanHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `C¹` map on an open set `U` is Lipschitz on every compact subset `K ⊆ U`. -/
theorem exists_lipschitzOnWith_of_contDiffOn_isCompact [ProperSpace E]
    {τ : E → F} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hτ : ContDiffOn ℝ 1 τ U) :
    ∃ L : ℝ≥0, LipschitzOnWith L τ K := by
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨0, by simp [LipschitzOnWith]⟩
  have hτ_cont : ContinuousOn τ K := hτ.continuousOn.mono hKU
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn hτ_cont.norm).bddAbove
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hM_bd : ∀ x ∈ K, ‖τ x‖ ≤ M := fun x hx ↦
    (hM₀ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  have hball : ∀ x : K, ∃ r > 0, ∃ L : ℝ≥0,
      closedBall x.val (2 * r) ⊆ U ∧ LipschitzOnWith L τ (closedBall x.val (2 * r)) := by
    intro ⟨x, hx⟩
    obtain ⟨ρ, hρ, hcl⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hKU hx))
    have hcomp : IsCompact (closedBall x ρ) := isCompact_closedBall x ρ
    have hdf : ContinuousOn (fderiv ℝ τ) (closedBall x ρ) :=
      ((hτ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hcl)
    obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hdf.norm).bddAbove
    let L : ℝ≥0 := (max 0 B).toNNReal
    have hdiff : ∀ y ∈ closedBall x ρ, DifferentiableAt ℝ τ y := fun y hy ↦
      (hτ.contDiffAt (hU.mem_nhds (hcl hy))).differentiableAt one_ne_zero
    have hlip : LipschitzOnWith L τ (closedBall x ρ) := by
      refine (convex_closedBall x ρ).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun y hy ↦ (hdiff y hy).hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
      exact (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)
    refine ⟨ρ / 2, half_pos hρ, L, ?_, ?_⟩
    · simpa [mul_div_cancel₀] using hcl
    · simpa [mul_div_cancel₀] using hlip
  choose r hr L hcl hlip using hball
  have hcov : K ⊆ ⋃ x : K, ball x.val (r x) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨t, htcov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (r x))
    (fun _ ↦ isOpen_ball) hcov
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hKe
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.1 (htcov hx)
    exact ⟨y, hy⟩
  let δ : ℝ := t.inf' htne r
  have hδ : 0 < δ := (Finset.lt_inf'_iff htne).2 fun y _ ↦ hr y
  let Lmax : ℝ≥0 := t.sup' htne L
  let C : ℝ≥0 := max Lmax (2 * M / δ).toNNReal
  refine ⟨C, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rcases lt_or_ge (dist x y) δ with hxy | hxy
  · obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (htcov hx)
    have hδz : δ ≤ r z := Finset.inf'_le r hzt
    have hxz' : x ∈ closedBall z.val (2 * r z) := by
      rw [mem_closedBall]
      exact (mem_ball.1 hxz).le.trans (by linarith [hr z])
    have hyz' : y ∈ closedBall z.val (2 * r z) := by
      rw [mem_closedBall]
      calc dist y z.val ≤ dist y x + dist x z.val := dist_triangle y x z.val
        _ = dist x y + dist x z.val := by rw [dist_comm]
        _ ≤ r z + r z := add_le_add (hxy.le.trans hδz) (mem_ball.1 hxz).le
        _ = 2 * r z := by ring
    have h1 := (hlip z).dist_le_mul x hxz' y hyz'
    have hLle : (L z : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast (Finset.le_sup' L hzt).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hLle dist_nonneg)
  · calc dist (τ x) (τ y) ≤ ‖τ x‖ + ‖τ y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * M := by linarith [hM_bd x hx, hM_bd y hy]
      _ = (2 * M / δ) * δ := by field_simp [hδ.ne']
      _ ≤ ((2 * M / δ).toNNReal : ℝ) * dist x y := by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact mul_le_mul_of_nonneg_left hxy (by positivity)
      _ ≤ (C : ℝ) * dist x y := by
        gcongr
        exact_mod_cast le_max_right Lmax _

/-- A function that is `C^k` on an open set `U` and vanishes outside a compact subset `K ⊆ U` is
globally `C^k`. -/
theorem contDiff_of_contDiffOn_of_eq_zero_of_notMem {k : WithTop ℕ∞} {g : E → F} {U K : Set E}
    (hU : IsOpen U) (hKc : IsClosed K) (hKU : K ⊆ U) (hg : ContDiffOn ℝ k g U)
    (hzero : ∀ y ∉ K, g y = 0) : ContDiff ℝ k g := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hg.contDiffAt (hU.mem_nhds hy)
  · have hyK : y ∈ Kᶜ := fun h ↦ hy (hKU h)
    have h0 : g =ᶠ[𝓝 y] 0 := by
      filter_upwards [hKc.isOpen_compl.mem_nhds hyK] with z hz
      exact hzero z hz
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- A `C¹` map on an open set `U` is `α`-Hölder on every compact subset `K ⊆ U` when `α ≤ 1`. -/
theorem exists_holderOnWith_of_contDiffOn_isCompact [ProperSpace E]
    {α : ℝ≥0} (hα1 : α ≤ 1) {g : E → F} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hg : ContDiffOn ℝ 1 g U) :
    ∃ H : ℝ≥0, HolderOnWith H α g K := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact hU hK hKU hg
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn (hg.continuousOn.mono hKU).norm).bddAbove
  let M : ℝ≥0 := (max 0 M₀).toNNReal
  have hM : ∀ x ∈ K, ‖g x‖ ≤ (M : ℝ) := fun x hx ↦ by
    rw [Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hM₀ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  exact ⟨L + 2 * M, hL.holderOnWith_of_norm_le hM hα1⟩

end EuclideanHelpers

section C0HolderEquiv

/-- The canonical linear isometry equivalence between `CkHolderSpace 0 α E F` and
`HolderSpace α E F`. -/
private def c0ToHolder {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : CkHolderSpace 0 α E F) : HolderSpace α E F :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (f : E → F) f.contDiff.continuous
      ‖f.iteratedFDeriv 0‖ fun x ↦ f.norm_apply_le_iteratedFDeriv_zero x)
    (by
      let curry0 := continuousMultilinearCurryFin0 ℝ E F
      have hcomp : (f : E → F) = curry0 ∘ iteratedFDeriv ℝ 0 (f : E → F) := by
        funext x
        simp [curry0, iteratedFDeriv_zero_apply]
      have hH := (curry0.isometry.lipschitzWith.holderWith).comp
        f.memHolder_iteratedFDeriv.holderWith
      rw [one_mul, one_mul, ← hcomp] at hH
      simpa using hH.memHolder)

private def holderToC0 {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : HolderSpace α E F) : CkHolderSpace 0 α E F :=
  CkHolderSpace.ofContDiff (g : E → F) (contDiff_zero.2 g.continuous)
    (fun i hi ↦ by
      have hi0 : i = 0 := Nat.le_zero.1 hi
      subst hi0
      refine ⟨‖g.toBoundedContinuousFunction‖, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, ← HolderSpace.toBoundedContinuousFunction_apply]
      exact g.toBoundedContinuousFunction.norm_coe_le_norm x)
    (by
      let curry0 := continuousMultilinearCurryFin0 ℝ E F
      have hcomp : iteratedFDeriv ℝ 0 (g : E → F) = curry0.symm ∘ (g : E → F) := by
        funext x
        ext m
        simp [curry0, iteratedFDeriv_zero_apply]
      rw [hcomp]
      have hH := (curry0.symm.isometry.lipschitzWith.holderWith).comp g.holderWith
      rw [one_mul, one_mul] at hH
      exact hH.memHolder)

private lemma c0ToHolder_apply {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : CkHolderSpace 0 α E F) (x : E) :
    c0ToHolder f x = f x := by
  simp [c0ToHolder]

private lemma holderToC0_apply {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : HolderSpace α E F) (x : E) :
    holderToC0 g x = g x :=
  congrFun (CkHolderSpace.coe_ofContDiff (g : E → F) _ _ _) x

/-- The canonical linear isometry equivalence between `CkHolderSpace 0 α E F` and
`HolderSpace α E F`. -/
def c0HolderEquiv (α : ℝ≥0) (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    CkHolderSpace 0 α E F ≃ₗᵢ[ℝ] HolderSpace α E F :=
  { toFun := c0ToHolder
    invFun := holderToC0
    map_add' := fun f g ↦ HolderSpace.ext fun x ↦ by
      simp only [c0ToHolder_apply, HolderSpace.add_apply, CkHolderSpace.coe_add, Pi.add_apply]
    map_smul' := fun c f ↦ HolderSpace.ext fun x ↦ by
      simp only [c0ToHolder_apply, RingHom.id_apply, HolderSpace.smul_apply,
        CkHolderSpace.coe_smul, Pi.smul_apply]
    left_inv := fun f ↦ CkHolderSpace.ext fun x ↦ by rw [holderToC0_apply, c0ToHolder_apply]
    right_inv := fun g ↦ HolderSpace.ext fun x ↦ by rw [c0ToHolder_apply, holderToC0_apply]
    norm_map' := fun f ↦ by
      let curry0 := continuousMultilinearCurryFin0 ℝ E F
      change ‖c0ToHolder f‖ = ‖f‖
      rw [HolderSpace.norm_def, CkHolderSpace.norm_eq]
      have hfin1 : ∑ i : Fin 1, ‖f.iteratedFDeriv i‖ = ‖f.iteratedFDeriv 0‖ :=
        Fin.sum_univ_one _
      rw [hfin1]
      have hsup : ‖(c0ToHolder f).toBoundedContinuousFunction‖ = ‖f.iteratedFDeriv 0‖ := by
        apply le_antisymm
        · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_
          rw [HolderSpace.toBoundedContinuousFunction_apply, c0ToHolder_apply]
          exact f.norm_apply_le_iteratedFDeriv_zero x
        · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_
          rw [← CkHolderSpace.iteratedFDeriv_eq, Fin.val_zero, norm_iteratedFDeriv_zero,
            ← c0ToHolder_apply, ← HolderSpace.toBoundedContinuousFunction_apply]
          exact (c0ToHolder f).toBoundedContinuousFunction.norm_coe_le_norm x
      have hsemi : nnHolderNorm α ((c0ToHolder f).toBoundedContinuousFunction : E → F) =
          nnHolderNorm α (iteratedFDeriv ℝ 0 (f : E → F)) := by
        have hfun : ((c0ToHolder f).toBoundedContinuousFunction : E → F) = (f : E → F) := by
          funext x
          rw [HolderSpace.toBoundedContinuousFunction_apply, c0ToHolder_apply]
        rw [hfun]
        have hcomp : iteratedFDeriv ℝ 0 (f : E → F) = curry0.symm ∘ (f : E → F) := by
          funext x
          ext m
          simp [curry0, iteratedFDeriv_zero_apply]
        have hcomp' : (f : E → F) = curry0 ∘ iteratedFDeriv ℝ 0 (f : E → F) := by
          funext x
          simp [curry0, iteratedFDeriv_zero_apply]
        apply le_antisymm
        · have hH := (curry0.isometry.lipschitzWith.holderWith).comp
            f.memHolder_iteratedFDeriv.holderWith
          rw [one_mul, one_mul, NNReal.coe_one, NNReal.rpow_one, ← hcomp'] at hH
          exact hH.nnholderNorm_le
        · have hH0 : HolderWith (nnHolderNorm α (f : E → F)) α (f : E → F) := by
            have h0 := (c0ToHolder f).holderWith
            have hcoe : ((c0ToHolder f : HolderSpace α E F) : E → F) = (f : E → F) :=
              funext (c0ToHolder_apply f)
            rwa [hcoe] at h0
          have hH := (curry0.symm.isometry.lipschitzWith.holderWith).comp hH0
          rw [one_mul, one_mul, NNReal.coe_one, NNReal.rpow_one, ← hcomp] at hH
          exact hH.nnholderNorm_le
      rw [hsup, hsemi] }

section C0Apply

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp]
theorem c0HolderEquiv_apply {α : ℝ≥0} (f : CkHolderSpace 0 α E F) (x : E) :
    c0HolderEquiv α E F f x = f x :=
  c0ToHolder_apply f x

@[simp]
theorem c0HolderEquiv_symm_apply {α : ℝ≥0} (g : HolderSpace α E F) (x : E) :
    (c0HolderEquiv α E F).symm g x = g x :=
  holderToC0_apply g x

end C0Apply

end C0HolderEquiv

/-! ### Part 2: Finite Smooth Atlas with Subordinate Partition of Unity -/

section ManifoldAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A finite smooth coordinate atlas on `M` with tripled coordinate balls inside chart targets and
a subordinate smooth partition of unity whose supports are compact inside the unit coordinate
balls. -/
structure ManifoldAtlas (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] where
  /-- Number of charts in the finite atlas. -/
  count : ℕ
  /-- Center point of each chart. -/
  center : Fin count → M
  /-- Base Euclidean radius of each chart ball. -/
  radius : Fin count → ℝ
  /-- Every chart radius is strictly positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- The tripled closed coordinate ball maps into the extended chart target. -/
  closedBall_subset_target : ∀ i,
    MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (closedBall ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I (center i) (center i)))
        (3 * radius i))
      (extChartAt I (center i)).target
  /-- Smooth partition of unity subordinate to the base coordinate balls. -/
  partition : Fin count → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯
  /-- Each partition function is nonnegative. -/
  partition_nonneg : ∀ i x, 0 ≤ partition i x
  /-- The partition functions sum to `1` everywhere on `M`. -/
  partition_sum_eq_one : ∀ x : M, ∑ i, partition i x = 1
  /-- Each partition function has topological support inside the corresponding base chart ball. -/
  tsupport_partition_subset : ∀ i,
    tsupport (partition i : M → ℝ) ⊆
      chartInvMap (I := I) (center i) ''
        ball ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I (center i) (center i)))
          (radius i)
  /-- Each partition function has compact topological support. -/
  isCompact_tsupport_partition : ∀ i, IsCompact (tsupport (partition i : M → ℝ))

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace ManifoldAtlas

variable (A : ManifoldAtlas I M)

/-- The Euclidean coordinate of the `i`-th chart center. -/
def chartOrigin (i : Fin A.count) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Module.finBasis ℝ E).euclideanEquivL (extChartAt I (A.center i) (A.center i))

/-- The base open coordinate ball of radius `r_i`. -/
def chartBall (i : Fin A.count) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ball (A.chartOrigin i) (A.radius i)

/-- The doubled open coordinate ball of radius `2 r_i`. -/
def chartBall2 (i : Fin A.count) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ball (A.chartOrigin i) (2 * A.radius i)

/-- The tripled open coordinate ball of radius `3 r_i`. -/
def chartBall3 (i : Fin A.count) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ball (A.chartOrigin i) (3 * A.radius i)

/-- The base closed coordinate ball of radius `r_i`. -/
def chartClosedBall (i : Fin A.count) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  closedBall (A.chartOrigin i) (A.radius i)

/-- The doubled closed coordinate ball of radius `2 r_i`. -/
def chartClosedBall2 (i : Fin A.count) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  closedBall (A.chartOrigin i) (2 * A.radius i)

/-- The tripled closed coordinate ball of radius `3 r_i`. -/
def chartClosedBall3 (i : Fin A.count) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  closedBall (A.chartOrigin i) (3 * A.radius i)

/-- The forward Euclidean coordinate map of the `i`-th chart. -/
def chartCoord (i : Fin A.count) (x : M) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Module.finBasis ℝ E).euclideanEquivL (extChartAt I (A.center i) x)

/-- The base chart open set on `M`. -/
def chartOpen (i : Fin A.count) : Set M :=
  chartInvMap (I := I) (A.center i) '' A.chartBall i

/-- The doubled chart open set on `M`. -/
def chartOpen2 (i : Fin A.count) : Set M :=
  chartInvMap (I := I) (A.center i) '' A.chartBall2 i

/-- The tripled chart open set on `M`. -/
def chartOpen3 (i : Fin A.count) : Set M :=
  chartInvMap (I := I) (A.center i) '' A.chartBall3 i

/-- The compact coordinate image of `tsupport (A.partition i)`. -/
def chartSupport (i : Fin A.count) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  A.chartCoord i '' tsupport (A.partition i : M → ℝ)

/-- The `i`-th partition function pulled back into its own Euclidean chart and extended by `0`. -/
def partitionChart (i : Fin A.count) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  (A.chartBall i).indicator fun y ↦ A.partition i (chartInvMap (I := I) (A.center i) y)

lemma mem_chartBall (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ A.chartBall i ↔ dist y (A.chartOrigin i) < A.radius i :=
  mem_ball

lemma mem_chartClosedBall2 (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ A.chartClosedBall2 i ↔ dist y (A.chartOrigin i) ≤ 2 * A.radius i :=
  mem_closedBall

lemma isCompact_chartClosedBall2 (i : Fin A.count) : IsCompact (A.chartClosedBall2 i) :=
  isCompact_closedBall _ _

lemma isOpen_chartBall (i : Fin A.count) : IsOpen (A.chartBall i) :=
  isOpen_ball

lemma convex_chartBall (i : Fin A.count) : Convex ℝ (A.chartBall i) :=
  convex_ball _ _

lemma isOpen_chartBall2 (i : Fin A.count) : IsOpen (A.chartBall2 i) :=
  isOpen_ball

lemma isOpen_chartBall3 (i : Fin A.count) : IsOpen (A.chartBall3 i) :=
  isOpen_ball

lemma mem_chartBall2 (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ A.chartBall2 i ↔ dist y (A.chartOrigin i) < 2 * A.radius i :=
  mem_ball

lemma mem_chartClosedBall (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ A.chartClosedBall i ↔ dist y (A.chartOrigin i) ≤ A.radius i :=
  mem_closedBall

lemma isCompact_chartClosedBall (i : Fin A.count) : IsCompact (A.chartClosedBall i) :=
  isCompact_closedBall _ _

lemma chartBall_subset_chartClosedBall (i : Fin A.count) :
    A.chartBall i ⊆ A.chartClosedBall i :=
  ball_subset_closedBall

lemma chartBall_subset_chartBall2 (i : Fin A.count) : A.chartBall i ⊆ A.chartBall2 i :=
  ball_subset_ball (by linarith [A.radius_pos i])

lemma chartBall2_subset_chartBall3 (i : Fin A.count) : A.chartBall2 i ⊆ A.chartBall3 i :=
  ball_subset_ball (by linarith [A.radius_pos i])

lemma chartBall3_subset_chartClosedBall3 (i : Fin A.count) :
    A.chartBall3 i ⊆ A.chartClosedBall3 i :=
  ball_subset_closedBall

lemma chartClosedBall_subset_chartBall2 (i : Fin A.count) :
    A.chartClosedBall i ⊆ A.chartBall2 i :=
  closedBall_subset_ball (by linarith [A.radius_pos i])

lemma chartClosedBall2_subset_chartBall3 (i : Fin A.count) :
    A.chartClosedBall2 i ⊆ A.chartBall3 i :=
  closedBall_subset_ball (by linarith [A.radius_pos i])

lemma mapsTo_chartClosedBall3 (i : Fin A.count) :
    MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (A.chartClosedBall3 i) (extChartAt I (A.center i)).target :=
  A.closedBall_subset_target i

lemma mapsTo_chartBall3 (i : Fin A.count) :
    MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (A.chartBall3 i) (extChartAt I (A.center i)).target :=
  (A.mapsTo_chartClosedBall3 i).mono_left (A.chartBall3_subset_chartClosedBall3 i)

lemma mapsTo_chartBall2 (i : Fin A.count) :
    MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (A.chartBall2 i) (extChartAt I (A.center i)).target :=
  (A.mapsTo_chartBall3 i).mono_left (A.chartBall2_subset_chartBall3 i)

lemma mapsTo_chartBall (i : Fin A.count) :
    MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (A.chartBall i) (extChartAt I (A.center i)).target :=
  (A.mapsTo_chartBall2 i).mono_left (A.chartBall_subset_chartBall2 i)

lemma chartCoord_chartInv (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartClosedBall3 i) :
    A.chartCoord i (chartInvMap (I := I) (A.center i) y) = y :=
  euclideanEquivL_extChartAt_chartInvMap (A.mapsTo_chartClosedBall3 i hy)

lemma chartInv_mem_source_of_mem (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartClosedBall3 i) :
    chartInvMap (I := I) (A.center i) y ∈ (extChartAt I (A.center i)).source := by
  rw [chartInvMap_apply]
  exact (extChartAt I (A.center i)).map_target (A.mapsTo_chartClosedBall3 i hy)

lemma chartInv_image_eq_inter (i : Fin A.count)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hs : s ⊆ A.chartClosedBall3 i) :
    chartInvMap (I := I) (A.center i) '' s =
      (extChartAt I (A.center i)).source ∩ A.chartCoord i ⁻¹' s := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨A.chartInv_mem_source_of_mem i (hs hy), ?_⟩
    rw [mem_preimage, A.chartCoord_chartInv i (hs hy)]
    exact hy
  · rintro ⟨hx, hxs⟩
    exact ⟨A.chartCoord i x, hxs, chartInvMap_euclideanEquivL_extChartAt hx⟩

lemma chartOpen_eq_inter (i : Fin A.count) :
    A.chartOpen i = (extChartAt I (A.center i)).source ∩ A.chartCoord i ⁻¹' A.chartBall i :=
  A.chartInv_image_eq_inter i ((A.chartBall_subset_chartBall2 i).trans
    ((A.chartBall2_subset_chartBall3 i).trans (A.chartBall3_subset_chartClosedBall3 i)))

lemma chartOpen2_eq_inter (i : Fin A.count) :
    A.chartOpen2 i = (extChartAt I (A.center i)).source ∩ A.chartCoord i ⁻¹' A.chartBall2 i :=
  A.chartInv_image_eq_inter i ((A.chartBall2_subset_chartBall3 i).trans
    (A.chartBall3_subset_chartClosedBall3 i))

lemma chartOpen3_eq_inter (i : Fin A.count) :
    A.chartOpen3 i = (extChartAt I (A.center i)).source ∩ A.chartCoord i ⁻¹' A.chartBall3 i :=
  A.chartInv_image_eq_inter i (A.chartBall3_subset_chartClosedBall3 i)

lemma chartOpen_subset_chartOpen2 (i : Fin A.count) : A.chartOpen i ⊆ A.chartOpen2 i :=
  image_mono (A.chartBall_subset_chartBall2 i)

lemma chartOpen2_subset_chartOpen3 (i : Fin A.count) : A.chartOpen2 i ⊆ A.chartOpen3 i :=
  image_mono (A.chartBall2_subset_chartBall3 i)

lemma chartOpen3_subset_source (i : Fin A.count) :
    A.chartOpen3 i ⊆ (extChartAt I (A.center i)).source := by
  rw [A.chartOpen3_eq_inter]
  exact inter_subset_left

lemma chartInv_chartCoord (i : Fin A.count) {x : M} (hx : x ∈ A.chartOpen3 i) :
    chartInvMap (I := I) (A.center i) (A.chartCoord i x) = x :=
  chartInvMap_euclideanEquivL_extChartAt (A.chartOpen3_subset_source i hx)

lemma chartCoord_mem_chartBall (i : Fin A.count) {x : M} (hx : x ∈ A.chartOpen i) :
    A.chartCoord i x ∈ A.chartBall i := by
  rw [A.chartOpen_eq_inter] at hx
  exact hx.2

lemma chartCoord_mem_chartBall2 (i : Fin A.count) {x : M} (hx : x ∈ A.chartOpen2 i) :
    A.chartCoord i x ∈ A.chartBall2 i := by
  rw [A.chartOpen2_eq_inter] at hx
  exact hx.2

lemma chartCoord_mem_chartBall3 (i : Fin A.count) {x : M} (hx : x ∈ A.chartOpen3 i) :
    A.chartCoord i x ∈ A.chartBall3 i := by
  rw [A.chartOpen3_eq_inter] at hx
  exact hx.2

lemma isOpen_chartOpen (i : Fin A.count) : IsOpen (A.chartOpen i) := by
  rw [A.chartOpen_eq_inter]
  have hpre : A.chartCoord i ⁻¹' A.chartBall i =
      extChartAt I (A.center i) ⁻¹'
        ((Module.finBasis ℝ E).euclideanEquivL ⁻¹' A.chartBall i) := rfl
  rw [hpre]
  exact isOpen_extChartAt_preimage' (A.center i)
    (isOpen_ball.preimage (Module.finBasis ℝ E).euclideanEquivL.continuous)

lemma isOpen_chartOpen2 (i : Fin A.count) : IsOpen (A.chartOpen2 i) := by
  rw [A.chartOpen2_eq_inter]
  have hpre : A.chartCoord i ⁻¹' A.chartBall2 i =
      extChartAt I (A.center i) ⁻¹'
        ((Module.finBasis ℝ E).euclideanEquivL ⁻¹' A.chartBall2 i) := rfl
  rw [hpre]
  exact isOpen_extChartAt_preimage' (A.center i)
    (isOpen_ball.preimage (Module.finBasis ℝ E).euclideanEquivL.continuous)

lemma isOpen_chartOpen3 (i : Fin A.count) : IsOpen (A.chartOpen3 i) := by
  rw [A.chartOpen3_eq_inter]
  have hpre : A.chartCoord i ⁻¹' A.chartBall3 i =
      extChartAt I (A.center i) ⁻¹'
        ((Module.finBasis ℝ E).euclideanEquivL ⁻¹' A.chartBall3 i) := rfl
  rw [hpre]
  exact isOpen_extChartAt_preimage' (A.center i)
    (isOpen_ball.preimage (Module.finBasis ℝ E).euclideanEquivL.continuous)

lemma continuousOn_chartCoord (i : Fin A.count) :
    ContinuousOn (A.chartCoord i) (A.chartOpen3 i) :=
  (Module.finBasis ℝ E).euclideanEquivL.continuous.comp_continuousOn
    ((continuousOn_extChartAt (A.center i)).mono (A.chartOpen3_subset_source i))

lemma contMDiffOn_chartCoord [IsManifold I ∞ M] (i : Fin A.count) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (A.chartCoord i) (A.chartOpen3 i) := by
  have hsub : A.chartOpen3 i ⊆ (chartAt H (A.center i)).source := by
    simpa [extChartAt_source] using A.chartOpen3_subset_source i
  exact (Module.finBasis ℝ E).euclideanEquivL.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_extChartAt (I := I) (x := A.center i)).mono hsub)

lemma contDiffOn_chartTransition [IsManifold I ∞ M] (i j : Fin A.count) :
    ContDiffOn ℝ ∞ (fun y ↦ A.chartCoord j (chartInvMap (I := I) (A.center i) y))
      (A.chartBall3 i ∩ chartInvMap (I := I) (A.center i) ⁻¹' A.chartOpen3 j) := by
  have hinv : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (chartInvMap (I := I) (A.center i))
      (A.chartBall3 i ∩ chartInvMap (I := I) (A.center i) ⁻¹' A.chartOpen3 j) :=
    contMDiffOn_chartInvMap (A.center i) ((A.mapsTo_chartBall3 i).mono_left inter_subset_left)
  exact ((A.contMDiffOn_chartCoord j).comp hinv inter_subset_right).contDiffOn

lemma chartSupport_subset_chartBall (i : Fin A.count) :
    A.chartSupport i ⊆ A.chartBall i := by
  rintro _ ⟨x, hx, rfl⟩
  exact A.chartCoord_mem_chartBall i (A.tsupport_partition_subset i hx)

lemma isCompact_chartSupport (i : Fin A.count) : IsCompact (A.chartSupport i) :=
  (A.isCompact_tsupport_partition i).image_of_continuousOn
    ((A.continuousOn_chartCoord i).mono
      ((A.tsupport_partition_subset i).trans
        ((A.chartOpen_subset_chartOpen2 i).trans (A.chartOpen2_subset_chartOpen3 i))))

lemma isClosed_chartSupport (i : Fin A.count) : IsClosed (A.chartSupport i) :=
  (A.isCompact_chartSupport i).isClosed

lemma chartInv_mem_tsupport_iff (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartBall i) :
    chartInvMap (I := I) (A.center i) y ∈ tsupport (A.partition i : M → ℝ) ↔
      y ∈ A.chartSupport i := by
  have hy3 : y ∈ A.chartClosedBall3 i :=
    (A.chartBall_subset_chartBall2 i).trans
      ((A.chartBall2_subset_chartBall3 i).trans (A.chartBall3_subset_chartClosedBall3 i)) hy
  constructor
  · intro h
    exact ⟨chartInvMap (I := I) (A.center i) y, h, A.chartCoord_chartInv i hy3⟩
  · rintro ⟨x, hx, rfl⟩
    have hx3 : x ∈ A.chartOpen3 i :=
      (A.chartOpen_subset_chartOpen2 i).trans (A.chartOpen2_subset_chartOpen3 i)
        (A.tsupport_partition_subset i hx)
    rwa [A.chartInv_chartCoord i hx3]

lemma partitionChart_of_mem (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartBall i) :
    A.partitionChart i y = A.partition i (chartInvMap (I := I) (A.center i) y) :=
  indicator_of_mem hy _

lemma partitionChart_eq_zero_of_notMem (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∉ A.chartSupport i) :
    A.partitionChart i y = 0 := by
  by_cases hball : y ∈ A.chartBall i
  · rw [A.partitionChart_of_mem i hball]
    have hnot : chartInvMap (I := I) (A.center i) y ∉ tsupport (A.partition i : M → ℝ) := by
      rwa [A.chartInv_mem_tsupport_iff i hball]
    exact image_eq_zero_of_notMem_tsupport hnot
  · exact indicator_of_notMem hball _

lemma tsupport_partitionChart_subset (i : Fin A.count) :
    tsupport (A.partitionChart i) ⊆ A.chartSupport i :=
  closure_minimal (fun y hy ↦ by
    by_contra hnot
    exact hy (A.partitionChart_eq_zero_of_notMem i hnot)) (A.isClosed_chartSupport i)

lemma partitionChart_nonneg (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : 0 ≤ A.partitionChart i y := by
  by_cases hy : y ∈ A.chartBall i
  · rw [A.partitionChart_of_mem i hy]
    exact A.partition_nonneg i _
  · rw [partitionChart, indicator_of_notMem hy]

lemma partitionChart_le_one (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : A.partitionChart i y ≤ 1 := by
  by_cases hy : y ∈ A.chartBall i
  · rw [A.partitionChart_of_mem i hy]
    have hle : A.partition i (chartInvMap (I := I) (A.center i) y) ≤
        ∑ j, A.partition j (chartInvMap (I := I) (A.center i) y) :=
      Finset.single_le_sum (fun j _ ↦ A.partition_nonneg j _) (Finset.mem_univ i)
    rwa [A.partition_sum_eq_one] at hle
  · rw [partitionChart, indicator_of_notMem hy]
    exact zero_le_one

lemma contDiff_partitionChart [IsManifold I ∞ M] (i : Fin A.count) :
    ContDiff ℝ ∞ (A.partitionChart i) := by
  refine contDiff_of_contDiffOn_of_eq_zero_of_notMem isOpen_ball (A.isClosed_chartSupport i)
    (A.chartSupport_subset_chartBall i) ?_ (fun y hy ↦ A.partitionChart_eq_zero_of_notMem i hy)
  have hcomp : ContDiffOn ℝ ∞ (fun y ↦ A.partition i (chartInvMap (I := I) (A.center i) y))
      (A.chartBall i) :=
    ((A.partition i).contMDiff.comp_contMDiffOn
      (contMDiffOn_chartInvMap (A.center i) (A.mapsTo_chartBall i))).contDiffOn
  exact hcomp.congr fun y hy ↦ A.partitionChart_of_mem i hy

lemma exists_bound_iteratedFDeriv_partitionChart [IsManifold I ∞ M] (i : Fin A.count) (k : ℕ) :
    ∃ N : ℝ≥0, ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j (A.partitionChart i) y‖ ≤ (N : ℝ) := by
  have hcd := A.contDiff_partitionChart i
  have hbd : ∀ j : Fin (k + 1), ∃ M : ℝ≥0, ∀ y,
      ‖iteratedFDeriv ℝ j (A.partitionChart i) y‖ ≤ (M : ℝ) := fun j ↦ by
    have hcont : Continuous (iteratedFDeriv ℝ j (A.partitionChart i)) :=
      hcd.continuous_iteratedFDeriv (by simp)
    obtain ⟨M₀, hM₀⟩ :=
      ((A.isCompact_chartSupport i).image_of_continuousOn hcont.continuousOn.norm).bddAbove
    refine ⟨(max 0 M₀).toNNReal, fun y ↦ ?_⟩
    by_cases hy : y ∈ A.chartSupport i
    · rw [Real.coe_toNNReal _ (le_max_left _ _)]
      exact (hM₀ ⟨y, hy, rfl⟩).trans (le_max_right _ _)
    · have h0 : A.partitionChart i =ᶠ[𝓝 y] 0 := by
        filter_upwards [(A.isClosed_chartSupport i).isOpen_compl.mem_nhds hy] with z hz
        exact A.partitionChart_eq_zero_of_notMem i hz
      rw [(h0.iteratedFDeriv ℝ j).self_of_nhds]
      have hzero : iteratedFDeriv ℝ j
          (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) y = 0 := by
        have hfn : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
        rw [hfn]
        cases (j : ℕ) with
        | zero =>
          ext m
          simp
        | succ m =>
          exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero m) (0 : ℝ)) y
      rw [hzero, norm_zero]
      exact NNReal.coe_nonneg _
  choose M hM using hbd
  refine ⟨Finset.univ.sup M, fun j hj y ↦ ?_⟩
  let idx : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have h1 := hM idx y
  exact h1.trans (by exact_mod_cast Finset.le_sup (f := M) (Finset.mem_univ idx))

end ManifoldAtlas

/-- Every compact Hausdorff smooth manifold without boundary admits a `ManifoldAtlas`. -/
theorem exists_manifoldAtlas [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] :
    Nonempty (ManifoldAtlas I M) := by
  let L := (Module.finBasis ℝ E).euclideanEquivL
  have hrad : ∀ p : M, ∃ r > 0,
      MapsTo L.symm (closedBall (L (extChartAt I p p)) (3 * r)) (extChartAt I p).target :=
    fun p ↦ by
      have hopen : IsOpen (L.symm ⁻¹' (extChartAt I p).target) :=
        (isOpen_extChartAt_target p).preimage L.symm.continuous
      have hmem : L (extChartAt I p p) ∈ L.symm ⁻¹' (extChartAt I p).target := by
        simp [L]
      obtain ⟨ρ, hρ, hcl⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
      refine ⟨ρ / 3, by positivity, fun y hy ↦ ?_⟩
      exact hcl (by simpa [mul_div_cancel₀] using hy)
  choose r hr_pos hr_maps using hrad
  let U : M → Set M := fun p ↦
    chartInvMap (I := I) p '' ball (L (extChartAt I p p)) (r p)
  have hU_eq : ∀ p : M, U p = (extChartAt I p).source ∩
      extChartAt I p ⁻¹' (L ⁻¹' ball (L (extChartAt I p p)) (r p)) := fun p ↦ by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy3 : y ∈ closedBall (L (extChartAt I p p)) (3 * r p) :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr_pos p]))) hy
      refine ⟨by rw [chartInvMap_apply]; exact (extChartAt I p).map_target (hr_maps p hy3), ?_⟩
      simp only [mem_preimage]
      simpa only [L, euclideanEquivL_extChartAt_chartInvMap (hr_maps p hy3)] using hy
    · rintro ⟨hx, hxb⟩
      exact ⟨L (extChartAt I p x), hxb, chartInvMap_euclideanEquivL_extChartAt hx⟩
  have hU_open : ∀ p : M, IsOpen (U p) := fun p ↦ by
    rw [hU_eq p]
    exact isOpen_extChartAt_preimage' p (isOpen_ball.preimage L.continuous)
  have hcov : (univ : Set M) ⊆ ⋃ p : M, U p := fun p _ ↦ by
    refine mem_iUnion.2 ⟨p, ?_⟩
    rw [hU_eq p]
    exact ⟨mem_extChartAt_source p, mem_ball_self (hr_pos p)⟩
  obtain ⟨t, htcov⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  let e : Fin t.card ≃ {p // p ∈ t} := t.equivFin.symm
  let c : Fin t.card → M := fun i ↦ (e i).val
  have hcov' : (univ : Set M) ⊆ ⋃ i : Fin t.card, U (c i) := fun x hx ↦ by
    obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.1 (htcov hx)
    refine mem_iUnion.2 ⟨e.symm ⟨p, hpt⟩, ?_⟩
    simpa [c] using hxp
  obtain ⟨ρ, hρsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : Fin t.card ↦ U (c i)) (fun i ↦ hU_open (c i)) hcov'
  refine ⟨⟨t.card, c, fun i ↦ r (c i), fun i ↦ hr_pos (c i), fun i ↦ hr_maps (c i),
    fun i ↦ ρ i, fun i x ↦ ρ.nonneg i x, fun x ↦ ?_, fun i ↦ hρsub i,
    fun i ↦ (isClosed_tsupport _).isCompact⟩⟩
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one (mem_univ x)

end ManifoldAtlas

/-! ### Part 3: Localization, Pushforward, Reassembly, and `0`-th Order Chart Transfer -/

section ChartTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace ManifoldAtlas

variable (A : ManifoldAtlas I M)

/-- Pull a function on `M` into the `i`-th Euclidean chart, weighted by `A.partition i` and
extended by `0` outside `A.chartBall i`. -/
def loc (f : M → ℝ) (i : Fin A.count) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  (A.chartBall i).indicator fun y ↦
    A.partition i (chartInvMap (I := I) (A.center i) y) * f (chartInvMap (I := I) (A.center i) y)

/-- Push a Euclidean function on the `j`-th tripled chart ball forward to `M`, extended by `0`
outside `A.chartOpen3 j`. -/
def pushforward (j : Fin A.count)
    (g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) : M → ℝ :=
  (A.chartOpen3 j).indicator fun x ↦ g (A.chartCoord j x)

/-- Reassemble a family of Euclidean chart functions into a global function on `M`. -/
def reassemble (v : Fin A.count → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) (x : M) : ℝ :=
  ∑ j, A.pushforward j (v j) x

lemma reassemble_apply (v : Fin A.count → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (x : M) : A.reassemble v x = ∑ j, A.pushforward j (v j) x := by
  rw [reassemble]

lemma loc_of_mem (f : M → ℝ) (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartBall i) :
    A.loc f i y =
      A.partition i (chartInvMap (I := I) (A.center i) y) *
        f (chartInvMap (I := I) (A.center i) y) :=
  indicator_of_mem hy _

lemma loc_eq_partitionChart_mul (f : M → ℝ) (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    A.loc f i y = A.partitionChart i y * f (chartInvMap (I := I) (A.center i) y) := by
  by_cases hy : y ∈ A.chartBall i
  · rw [A.loc_of_mem f i hy, A.partitionChart_of_mem i hy]
  · rw [loc, indicator_of_notMem hy, partitionChart, indicator_of_notMem hy, zero_mul]

lemma loc_eq_zero_of_notMem (f : M → ℝ) (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∉ A.chartSupport i) :
    A.loc f i y = 0 := by
  rw [A.loc_eq_partitionChart_mul, A.partitionChart_eq_zero_of_notMem i hy, zero_mul]

lemma pushforward_of_mem (j : Fin A.count)
    (g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) {x : M} (hx : x ∈ A.chartOpen3 j) :
    A.pushforward j g x = g (A.chartCoord j x) :=
  indicator_of_mem hx _

lemma pushforward_of_notMem (j : Fin A.count)
    (g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) {x : M} (hx : x ∉ A.chartOpen3 j) :
    A.pushforward j g x = 0 :=
  indicator_of_notMem hx _

lemma pushforward_loc (f : M → ℝ) (j : Fin A.count) (x : M) :
    A.pushforward j (A.loc f j) x = A.partition j x * f x := by
  by_cases hx : x ∈ A.chartOpen j
  · have hx3 : x ∈ A.chartOpen3 j :=
      (A.chartOpen_subset_chartOpen2 j).trans (A.chartOpen2_subset_chartOpen3 j) hx
    rw [A.pushforward_of_mem j _ hx3, A.loc_of_mem f j (A.chartCoord_mem_chartBall j hx),
      A.chartInv_chartCoord j hx3]
  · have hpart0 : A.partition j x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.tsupport_partition_subset j h)
    rw [hpart0, zero_mul]
    by_cases hx3 : x ∈ A.chartOpen3 j
    · rw [A.pushforward_of_mem j _ hx3]
      have hnb : A.chartCoord j x ∉ A.chartBall j := by
        intro hb
        apply hx
        rw [A.chartOpen_eq_inter]
        exact ⟨A.chartOpen3_subset_source j hx3, hb⟩
      exact indicator_of_notMem hnb _
    · exact A.pushforward_of_notMem j _ hx3

lemma reassemble_loc (f : M → ℝ) : A.reassemble (A.loc f) = f := by
  funext x
  dsimp [reassemble]
  simp_rw [A.pushforward_loc f]
  rw [← Finset.sum_mul, A.partition_sum_eq_one, one_mul]

lemma pushforward_contMDiff [IsManifold I ∞ M] [T2Space M] {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (j : Fin A.count)
    {g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hSc : IsCompact S) (hS : S ⊆ A.chartBall3 j) (hg : ContDiff ℝ k g)
    (hzero : ∀ y ∉ S, g y = 0) :
    ContMDiff I 𝓘(ℝ, ℝ) k (A.pushforward j g) := by
  have hS_img_comp : IsCompact (chartInvMap (I := I) (A.center j) '' S) :=
    hSc.image_of_continuousOn
      (continuousOn_chartInvMap (A.center j) ((A.mapsTo_chartBall3 j).mono_left hS))
  have hS_img_closed : IsClosed (chartInvMap (I := I) (A.center j) '' S) := hS_img_comp.isClosed
  intro x
  by_cases hx : x ∈ A.chartOpen3 j
  · have hmd : ContMDiffOn I 𝓘(ℝ, ℝ) k (fun z ↦ g (A.chartCoord j z)) (A.chartOpen3 j) :=
      (hg.contMDiff.comp_contMDiffOn ((A.contMDiffOn_chartCoord j).of_le hk))
    have hcongr : A.pushforward j g =ᶠ[𝓝 x] fun z ↦ g (A.chartCoord j z) := by
      filter_upwards [(A.isOpen_chartOpen3 j).mem_nhds hx] with z hz
      exact A.pushforward_of_mem j g hz
    exact (hmd.contMDiffAt ((A.isOpen_chartOpen3 j).mem_nhds hx)).congr_of_eventuallyEq hcongr
  · have hnot : x ∉ chartInvMap (I := I) (A.center j) '' S :=
      fun h ↦ hx (image_mono hS h)
    have h0 : A.pushforward j g =ᶠ[𝓝 x] 0 := by
      filter_upwards [hS_img_closed.isOpen_compl.mem_nhds hnot] with z hz
      by_cases hz3 : z ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j g hz3]
        apply hzero
        intro hmem
        apply hz
        exact ⟨A.chartCoord j z, hmem, A.chartInv_chartCoord j hz3⟩
      · exact A.pushforward_of_notMem j g hz3
    exact contMDiffAt_const.congr_of_eventuallyEq h0

/-- **0-th order chart transfer operator**: pushes a `HolderSpace` function supported in a compact
subset `S ⊆ A.chartBall3 j` forward to `M` and pulls it back into chart `i`, weighted by
`A.partition i`. -/
def chartTransferCLM [IsManifold I ∞ M] [T2Space M] (i j : Fin A.count)
    {S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hSc : IsCompact S) (hS : S ⊆ A.chartBall3 j) (α : ℝ≥0) (hα1 : α ≤ 1) :
    supportedHolderSubmodule (Y := ℝ) α S →L[ℝ] HolderSpace α
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ := by
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let U : Set E_d := A.chartBall i ∩ chartInvMap (I := I) (A.center i) ⁻¹' A.chartOpen3 j
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn (chartInvMap (I := I) (A.center i)) (A.chartBall i) :=
      continuousOn_chartInvMap (A.center i) (A.mapsTo_chartBall i)
    exact hcont.isOpen_inter_preimage isOpen_ball (A.isOpen_chartOpen3 j)
  let T : Set M := chartInvMap (I := I) (A.center j) '' S
  have hT_comp : IsCompact T :=
    hSc.image_of_continuousOn
      (continuousOn_chartInvMap (A.center j) ((A.mapsTo_chartBall3 j).mono_left hS))
  have hT_closed : IsClosed T := hT_comp.isClosed
  let K : Set E_d := A.chartSupport i ∩ chartInvMap (I := I) (A.center i) ⁻¹' T
  have hK_closed : IsClosed K := by
    have hcont : ContinuousOn (chartInvMap (I := I) (A.center i)) (A.chartSupport i) :=
      continuousOn_chartInvMap (A.center i)
        ((A.mapsTo_chartBall i).mono_left (A.chartSupport_subset_chartBall i))
    exact hcont.preimage_isClosed_of_isClosed (A.isClosed_chartSupport i) hT_closed
  have hK_comp : IsCompact K := (A.isCompact_chartSupport i).of_isClosed_subset hK_closed
    inter_subset_left
  have hKU : K ⊆ U := fun y hy ↦ ⟨A.chartSupport_subset_chartBall i hy.1, image_mono hS hy.2⟩
  have hthick : ∃ δ : ℝ, 0 < δ ∧ cthickening δ K ⊆ U :=
    hK_comp.exists_cthickening_subset_open hU_open hKU
  let δ : ℝ := Classical.choose hthick
  have hδ_pos : 0 < δ := (Classical.choose_spec hthick).1
  have hδ_sub : cthickening δ K ⊆ U := (Classical.choose_spec hthick).2
  have hW_comp : IsCompact (cthickening δ K) := hK_comp.cthickening
  let τ : E_d → E_d := fun y ↦ A.chartCoord j (chartInvMap (I := I) (A.center i) y)
  have hτ_cd : ContDiffOn ℝ 1 τ U :=
    ((A.contDiffOn_chartTransition i j).mono
      (inter_subset_inter_left _ ((A.chartBall_subset_chartBall2 i).trans
        (A.chartBall2_subset_chartBall3 i)))).of_le (by simp)
  have hτ_lip_ex : ∃ L : ℝ≥0, LipschitzOnWith L τ (cthickening δ K) :=
    exists_lipschitzOnWith_of_contDiffOn_isCompact hU_open hW_comp hδ_sub hτ_cd
  let L : ℝ≥0 := Classical.choose hτ_lip_ex
  have hL : LipschitzOnWith L τ (cthickening δ K) := Classical.choose_spec hτ_lip_ex
  have hψ_holder_ex : ∃ Hψ : ℝ≥0, HolderWith Hψ α (A.partitionChart i) := by
    obtain ⟨N, hN⟩ := A.exists_bound_iteratedFDeriv_partitionChart i 1
    have hcd1 : ContDiffOn ℝ (1 : ℕ) (A.partitionChart i) univ :=
      (A.contDiff_partitionChart i).contDiffOn.of_le (by simp)
    have hlow := hcd1.holderOnWith_iteratedFDeriv_of_lt
      (k := 1) isOpen_univ convex_univ Nat.zero_lt_one hα1
      (fun x _ ↦ hN 0 (Nat.zero_le 1) x) (fun x _ ↦ hN 1 le_rfl x)
    have hH := holderOnWith_univ.1 hlow
    have hiso := (continuousMultilinearCurryFin0 ℝ E_d ℝ).isometry
    have hcomp := hiso.lipschitzWith.holderWith.comp hH
    rw [one_mul, one_mul, NNReal.coe_one, NNReal.rpow_one] at hcomp
    have hfn : continuousMultilinearCurryFin0 ℝ E_d ℝ ∘ iteratedFDeriv ℝ 0 (A.partitionChart i) =
        A.partitionChart i := by
      funext x
      simp [iteratedFDeriv_zero_apply]
    rw [hfn] at hcomp
    exact ⟨N + 2 * N, hcomp⟩
  let Hψ : ℝ≥0 := Classical.choose hψ_holder_ex
  have hHψ : HolderWith Hψ α (A.partitionChart i) := Classical.choose_spec hψ_holder_ex
  let Ffun : supportedHolderSubmodule (Y := ℝ) α S → E_d → ℝ := fun g y ↦
    A.loc (A.pushforward j (g : HolderSpace α E_d ℝ)) i y
  have hF_eq_U : ∀ g y, y ∈ U → Ffun g y = A.partitionChart i y * (g : HolderSpace α E_d ℝ) (τ y) :=
    fun g y hy ↦ by
      dsimp only [Ffun]
      rw [A.loc_eq_partitionChart_mul, A.pushforward_of_mem j _ hy.2]
  have hF_zero : ∀ g y, y ∉ K → Ffun g y = 0 := fun g y hy ↦ by
    by_cases hs : y ∈ A.chartSupport i
    · have hnotT : chartInvMap (I := I) (A.center i) y ∉ T := fun hT ↦ hy ⟨hs, hT⟩
      dsimp only [Ffun]
      rw [A.loc_eq_partitionChart_mul]
      by_cases h3 : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j _ h3]
        have hnotS : A.chartCoord j (chartInvMap (I := I) (A.center i) y) ∉ S := by
          intro hmem
          exact hnotT ⟨_, hmem, A.chartInv_chartCoord j h3⟩
        rw [mem_supportedHolderSubmodule_iff.1 g.property _ hnotS, mul_zero]
      · rw [A.pushforward_of_notMem j _ h3, mul_zero]
    · exact A.loc_eq_zero_of_notMem _ i hs
  have hF_bd : ∀ g y, ‖Ffun g y‖ ≤ ‖g‖ := fun g y ↦ by
    by_cases hy : y ∈ K
    · rw [hF_eq_U g y (hKU hy), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (A.partitionChart_nonneg i y)]
      calc A.partitionChart i y * |(g : HolderSpace α E_d ℝ) (τ y)|
          ≤ 1 * ‖(g : HolderSpace α E_d ℝ)‖ := mul_le_mul (A.partitionChart_le_one i y)
            ((g : HolderSpace α E_d ℝ).norm_apply_le (τ y)) (abs_nonneg _) zero_le_one
        _ = ‖g‖ := by rw [one_mul, Submodule.norm_coe]
    · rw [hF_zero g y hy, norm_zero]
      exact norm_nonneg g
  have hF_cont : ∀ g, Continuous (Ffun g) := fun g ↦ by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · have h1 : ContinuousAt (fun z ↦ A.partitionChart i z * (g : HolderSpace α E_d ℝ) (τ z)) y :=
        ((A.contDiff_partitionChart i).continuous.continuousAt).mul
          (((g : HolderSpace α E_d ℝ).continuous.comp_continuousOn hτ_cd.continuousOn).continuousAt
            (hU_open.mem_nhds hy))
      refine h1.congr ?_
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact (hF_eq_U g z hz).symm
    · have hyK : y ∈ Kᶜ := fun h ↦ hy (hKU h)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
      exact (hF_zero g z hz).symm
  let C_H : ℝ≥0 := max ((2 / δ ^ (α : ℝ)).toNNReal) (Hψ + L ^ (α : ℝ))
  have hF_holder : ∀ g, HolderWith (C_H * ‖g‖₊) α (Ffun g) := fun g ↦ by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    by_cases hnot : x ∉ K ∧ y ∉ K
    · rw [hF_zero g x hnot.1, hF_zero g y hnot.2, dist_self]
      positivity
    · rcases le_or_gt δ (dist x y) with hfar | hnear
      · have hδpow : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ_pos _
        calc dist (Ffun g x) (Ffun g y)
            ≤ ‖Ffun g x‖ + ‖Ffun g y‖ := dist_le_norm_add_norm _ _
          _ ≤ 2 * ‖g‖ := by linarith [hF_bd g x, hF_bd g y]
          _ = (2 / δ ^ (α : ℝ)) * ‖g‖ * δ ^ (α : ℝ) := by field_simp [hδpow.ne']
          _ ≤ ((2 / δ ^ (α : ℝ)).toNNReal : ℝ) * ‖g‖ * dist x y ^ (α : ℝ) := by
            rw [Real.coe_toNNReal _ (by positivity)]
            gcongr
          _ ≤ ((C_H * ‖g‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast
            gcongr
            exact_mod_cast le_max_left _ _
      · have hxW : x ∈ cthickening δ K := by
          rcases not_and_or.1 hnot with hxK | hyK
          · exact self_subset_cthickening (E := K) (not_not.1 hxK)
          · exact mem_cthickening_of_dist_le x y δ K (not_not.1 hyK) hnear.le
        have hyW : y ∈ cthickening δ K := by
          rcases not_and_or.1 hnot with hxK | hyK
          · rw [dist_comm] at hnear
            exact mem_cthickening_of_dist_le y x δ K (not_not.1 hxK) hnear.le
          · exact self_subset_cthickening (E := K) (not_not.1 hyK)
        rw [hF_eq_U g x (hδ_sub hxW), hF_eq_U g y (hδ_sub hyW), dist_eq_norm]
        have hsplit : A.partitionChart i x * (g : HolderSpace α E_d ℝ) (τ x) -
            A.partitionChart i y * (g : HolderSpace α E_d ℝ) (τ y) =
            (A.partitionChart i x - A.partitionChart i y) * (g : HolderSpace α E_d ℝ) (τ x) +
            A.partitionChart i y * ((g : HolderSpace α E_d ℝ) (τ x) -
              (g : HolderSpace α E_d ℝ) (τ y)) := by ring
        rw [hsplit]
        have h1 : ‖(A.partitionChart i x - A.partitionChart i y) *
            (g : HolderSpace α E_d ℝ) (τ x)‖ ≤
            (Hψ : ℝ) * dist x y ^ (α : ℝ) * ‖g‖ := by
          rw [norm_mul, ← dist_eq_norm]
          exact mul_le_mul (hHψ.dist_le x y)
            (by rw [← Submodule.norm_coe]; exact (g : HolderSpace α E_d ℝ).norm_apply_le (τ x))
            (norm_nonneg _) (by positivity)
        have h2 : ‖A.partitionChart i y * ((g : HolderSpace α E_d ℝ) (τ x) -
            (g : HolderSpace α E_d ℝ) (τ y))‖ ≤
            (L : ℝ) ^ (α : ℝ) * ‖g‖ * dist x y ^ (α : ℝ) := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (A.partitionChart_nonneg i y),
            ← dist_eq_norm]
          calc A.partitionChart i y * dist ((g : HolderSpace α E_d ℝ) (τ x))
                ((g : HolderSpace α E_d ℝ) (τ y))
              ≤ 1 * (‖(g : HolderSpace α E_d ℝ)‖ * dist (τ x) (τ y) ^ (α : ℝ)) :=
                mul_le_mul (A.partitionChart_le_one i y)
                  ((g : HolderSpace α E_d ℝ).holderWith_nnnorm.dist_le (τ x) (τ y))
                  dist_nonneg zero_le_one
            _ ≤ ‖g‖ * ((L : ℝ) * dist x y) ^ (α : ℝ) := by
                rw [one_mul, Submodule.norm_coe]
                gcongr
                exact hL.dist_le_mul x hxW y hyW
            _ = (L : ℝ) ^ (α : ℝ) * ‖g‖ * dist x y ^ (α : ℝ) := by
                rw [Real.mul_rpow L.coe_nonneg dist_nonneg]
                ring
        calc ‖(A.partitionChart i x - A.partitionChart i y) * (g : HolderSpace α E_d ℝ) (τ x) +
              A.partitionChart i y * ((g : HolderSpace α E_d ℝ) (τ x) -
                (g : HolderSpace α E_d ℝ) (τ y))‖
            ≤ (Hψ : ℝ) * dist x y ^ (α : ℝ) * ‖g‖ +
              (L : ℝ) ^ (α : ℝ) * ‖g‖ * dist x y ^ (α : ℝ) :=
              (norm_add_le _ _).trans (add_le_add h1 h2)
          _ = ((Hψ : ℝ) + (L : ℝ) ^ (α : ℝ)) * ‖g‖ * dist x y ^ (α : ℝ) := by ring
          _ ≤ ((C_H * ‖g‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
              push_cast
              gcongr
              have hle : Hψ + L ^ (α : ℝ) ≤ C_H := le_max_right _ _
              exact_mod_cast hle
  let toHolder : supportedHolderSubmodule (Y := ℝ) α S → HolderSpace α E_d ℝ := fun g ↦
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (Ffun g) (hF_cont g) ‖g‖ (hF_bd g))
      (by simpa using (hF_holder g).memHolder)
  have htoHolder_apply : ∀ g y, toHolder g y = Ffun g y := fun g y ↦ by
    simp [toHolder]
  exact LinearMap.mkContinuous
    { toFun := toHolder
      map_add' := fun g₁ g₂ ↦ HolderSpace.ext fun y ↦ by
        rw [HolderSpace.add_apply, htoHolder_apply, htoHolder_apply, htoHolder_apply]
        dsimp only [Ffun]
        by_cases hy : y ∈ A.chartBall i
        · rw [A.loc_of_mem _ i hy, A.loc_of_mem _ i hy, A.loc_of_mem _ i hy]
          by_cases h3 : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
          · rw [A.pushforward_of_mem j _ h3, A.pushforward_of_mem j _ h3,
              A.pushforward_of_mem j _ h3]
            change A.partition i _ * ((g₁ : HolderSpace α E_d ℝ) _ + (g₂ : HolderSpace α E_d ℝ) _) =
              _
            ring
          · simp only [A.pushforward_of_notMem j _ h3, mul_zero, add_zero]
        · simp [loc, indicator_of_notMem hy]
      map_smul' := fun c g ↦ HolderSpace.ext fun y ↦ by
        rw [RingHom.id_apply, HolderSpace.smul_apply, smul_eq_mul,
          htoHolder_apply, htoHolder_apply]
        dsimp only [Ffun]
        by_cases hy : y ∈ A.chartBall i
        · rw [A.loc_of_mem _ i hy, A.loc_of_mem _ i hy]
          by_cases h3 : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
          · rw [A.pushforward_of_mem j _ h3, A.pushforward_of_mem j _ h3]
            change A.partition i _ * (c * (g : HolderSpace α E_d ℝ) _) = _
            ring
          · simp only [A.pushforward_of_notMem j _ h3, mul_zero]
        · simp [loc, indicator_of_notMem hy] }
    (1 + (C_H : ℝ)) fun g ↦ by
      change ‖toHolder g‖ ≤ (1 + (C_H : ℝ)) * ‖g‖
      have hfun : (toHolder g : E_d → ℝ) = Ffun g := funext (htoHolder_apply g)
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖g‖) (K := C_H * ‖g‖₊)
        (norm_nonneg g) (fun y ↦ by rw [htoHolder_apply]; exact hF_bd g y)
        (by rw [hfun]; exact hF_holder g)).trans ?_
      push_cast
      linarith

@[simp]
theorem chartTransferCLM_apply [IsManifold I ∞ M] [T2Space M] (i j : Fin A.count)
    {S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hSc : IsCompact S) (hS : S ⊆ A.chartBall3 j) (α : ℝ≥0) (hα1 : α ≤ 1)
    (g : supportedHolderSubmodule (Y := ℝ) α S)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    A.chartTransferCLM i j hSc hS α hα1 g y =
      A.loc (A.pushforward j (g : HolderSpace α _ ℝ)) i y := by
  simp [chartTransferCLM]

end ManifoldAtlas

end ChartTransfer


end TauCeti.Manifold
