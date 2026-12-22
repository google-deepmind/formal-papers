/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeGreen
public import PaperLib.Geometry.Riemannian.HodgeSobolev
public import PaperLib.Geometry.Riemannian.L2Form
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# `L²` Hodge Orthogonal Decomposition and Closed Hodge Subspaces

On a compact Hausdorff boundaryless oriented smooth Riemannian manifold `(M, g, o)` of dimension
`m = p + q` (`m ≥ 1`), this module establishes the Hilbert-space `L²` Hodge decomposition of
`TauCeti.HodgeL2 o hpq`:

1. Closed `L²` Hodge subspaces `harmonicL2Submodule`, `exactL2Submodule`, `coexactL2Submodule`,
   with continuous orthogonal projections `harmonicL2Proj`, `exactL2Proj`, and `coexactL2Proj`.
2. Pairwise `L²` orthogonality of harmonic, exact, and coexact `L²` subspaces and mutual
   annihilation of the projections.
3. The orthogonal decomposition `exactL2Submodule ⊔ coexactL2Submodule ⊔ harmonicL2Submodule = ⊤`,
   unique three-way `L²` splitting, Pythagorean norm identity, orthogonal complements
   (`(coexactL2Submodule o hpq)ᗮ = exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq`),
   closedness and projection properties of sums, smooth Hodge projector compatibility, and
   `hodgeStarL2` invariance.

## Main declarations

* `DifferentialForm.harmonicL2Submodule`, `DifferentialForm.exactL2Submodule`,
  `DifferentialForm.coexactL2Submodule`: closed `L²` Hodge subspaces, with projections
  `DifferentialForm.harmonicL2Proj`, `DifferentialForm.exactL2Proj`,
  `DifferentialForm.coexactL2Proj`.
* `DifferentialForm.inner_eq_zero_of_mem_harmonic_of_mem_exact`,
  `DifferentialForm.inner_eq_zero_of_mem_harmonic_of_mem_coexact`,
  `DifferentialForm.inner_eq_zero_of_mem_exact_of_mem_coexact`: pairwise `L²` orthogonality.
* `DifferentialForm.l2HodgeDecomposition_sup_eq_top`,
  `DifferentialForm.existsUnique_l2HodgeDecomposition`,
  `DifferentialForm.norm_sq_eq_sum_l2HodgeProjections`,
  `DifferentialForm.orthogonal_coexactL2Submodule_eq_exact_sup_harmonic`.
* `DifferentialForm.map_hodgeStarL2_exactL2Submodule`,
  `DifferentialForm.map_hodgeStarL2_coexactL2Submodule`,
  `DifferentialForm.map_hodgeStarL2_harmonicL2Submodule`,
  `DifferentialForm.mem_coexactL2Submodule_iff_mem_map_hodgeStarL2`.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace DifferentialForm

/-! ### Section 1: Closed `L²` Hodge Submodules and Projections -/

section Submodules

private lemma inner_starProjection_left {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (u v : E) :
    ⟪K.starProjection u, v⟫ = ⟪u, K.starProjection v⟫ := by
  have h1 : ⟪K.starProjection u, v - K.starProjection v⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem u)
      (K.sub_starProjection_mem_orthogonal v)
  have h2 : ⟪u - K.starProjection u, K.starProjection v⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem v)
      (K.sub_starProjection_mem_orthogonal u)
  rw [inner_sub_right, sub_eq_zero] at h1; rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m p q : ℕ} [NeZero m]

/-- The `L²` harmonic `p`-form subspace `TauCeti.toH (ℋ^p(M)) ⊆ TauCeti.HodgeL2 o hpq`. -/
def harmonicL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    Submodule ℝ (TauCeti.HodgeL2 o hpq) :=
  (TauCeti.harmonicForms o hpq).map (TauCeti.toH o hpq)

/-- Definitional formula for `harmonicL2Submodule`. -/
theorem harmonicL2Submodule_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    harmonicL2Submodule o hpq = (TauCeti.harmonicForms o hpq).map (TauCeti.toH o hpq) := by rfl

/-- Membership characterization for `harmonicL2Submodule`. -/
theorem mem_harmonicL2Submodule_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    w ∈ harmonicL2Submodule o hpq ↔
      ∃ α ∈ TauCeti.harmonicForms o hpq, TauCeti.toH o hpq α = w := by
  rw [harmonicL2Submodule_def, Submodule.mem_map]

/-- Smooth harmonic forms embed into `harmonicL2Submodule`. -/
theorem toH_mem_harmonicL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) {α : TauCeti.SmoothForm I M ℝ p} (hα : α ∈ TauCeti.harmonicForms o hpq) :
    TauCeti.toH o hpq α ∈ harmonicL2Submodule o hpq :=
  (mem_harmonicL2Submodule_iff o hpq _).2 ⟨α, hα, rfl⟩

/-- A smooth `p`-form lies in `harmonicL2Submodule` iff it is harmonic. -/
@[simp] theorem toH_mem_harmonicL2Submodule_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (α : TauCeti.SmoothForm I M ℝ p) :
    TauCeti.toH o hpq α ∈ harmonicL2Submodule o hpq ↔ α ∈ TauCeti.harmonicForms o hpq := by
  rw [mem_harmonicL2Submodule_iff]
  exact ⟨fun ⟨_, hβ, h⟩ ↦ (TauCeti.toH_injective o hpq h) ▸ hβ, fun h ↦ ⟨α, h, rfl⟩⟩

/-- The `L²` exact `p`-form subspace `closure (TauCeti.toH (B^p(M))) ⊆ TauCeti.HodgeL2 o hpq`. -/
def exactL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    Submodule ℝ (TauCeti.HodgeL2 o hpq) :=
  ((TauCeti.exactForms I M p).map (TauCeti.toH o hpq)).topologicalClosure

/-- Definitional formula for `exactL2Submodule`. -/
theorem exactL2Submodule_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    exactL2Submodule o hpq =
      ((TauCeti.exactForms I M p).map (TauCeti.toH o hpq)).topologicalClosure := by rfl

/-- Smooth exact forms embed into `exactL2Submodule`. -/
theorem toH_mem_exactL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    {α : TauCeti.SmoothForm I M ℝ p} (hα : α ∈ TauCeti.exactForms I M p) :
    TauCeti.toH o hpq α ∈ exactL2Submodule o hpq :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hα)

/-- `exactL2Submodule` is closed in `TauCeti.HodgeL2 o hpq`. -/
theorem isClosed_exactL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) : IsClosed (exactL2Submodule o hpq : Set (TauCeti.HodgeL2 o hpq)) :=
  Submodule.isClosed_topologicalClosure _

/-- `exactL2Submodule` admits an orthogonal projection in `TauCeti.HodgeL2 o hpq`. -/
theorem hasOrthogonalProjection_exactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (exactL2Submodule o hpq).HasOrthogonalProjection :=
  have _ : CompleteSpace (exactL2Submodule o hpq) :=
    (isClosed_exactL2Submodule o hpq).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := exactL2Submodule o hpq)

/-- In degree `0`, `exactL2Submodule` vanishes. -/
@[simp] theorem exactL2Submodule_zero (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : 0 + q = m) : exactL2Submodule o hpq = ⊥ := by
  rw [exactL2Submodule_def, TauCeti.exactForms_zero, Submodule.map_bot, ← SetLike.coe_set_eq,
    Submodule.topologicalClosure_coe, Submodule.bot_coe, closure_singleton]

/-- The `L²` coexact `p`-form subspace `closure (TauCeti.toH (B*_p(M)))`. -/
def coexactL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    Submodule ℝ (TauCeti.HodgeL2 o hpq) :=
  ((TauCeti.coexactForms o hpq).map (TauCeti.toH o hpq)).topologicalClosure

/-- Definitional formula for `coexactL2Submodule`. -/
theorem coexactL2Submodule_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    coexactL2Submodule o hpq =
      ((TauCeti.coexactForms o hpq).map (TauCeti.toH o hpq)).topologicalClosure := by rfl

/-- Smooth coexact forms embed into `coexactL2Submodule`. -/
theorem toH_mem_coexactL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) {α : TauCeti.SmoothForm I M ℝ p} (hα : α ∈ TauCeti.coexactForms o hpq) :
    TauCeti.toH o hpq α ∈ coexactL2Submodule o hpq :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hα)

/-- `coexactL2Submodule` is closed in `TauCeti.HodgeL2 o hpq`. -/
theorem isClosed_coexactL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) : IsClosed (coexactL2Submodule o hpq : Set (TauCeti.HodgeL2 o hpq)) :=
  Submodule.isClosed_topologicalClosure _

/-- `coexactL2Submodule` admits an orthogonal projection in `TauCeti.HodgeL2 o hpq`. -/
theorem hasOrthogonalProjection_coexactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (coexactL2Submodule o hpq).HasOrthogonalProjection :=
  have _ : CompleteSpace (coexactL2Submodule o hpq) :=
    (isClosed_coexactL2Submodule o hpq).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := coexactL2Submodule o hpq)

/-- `(coexactL2Submodule o hpq)ᗮ` admits an orthogonal projection. -/
theorem coexactL2Submodule_orthogonal_projection
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    ((coexactL2Submodule o hpq)ᗮ).HasOrthogonalProjection :=
  have _ := (Submodule.isClosed_orthogonal (K := coexactL2Submodule o hpq)).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := (coexactL2Submodule o hpq)ᗮ)

/-- In top degree `p = m` (`q = 0`), `coexactL2Submodule` vanishes. -/
@[simp] theorem coexactL2Submodule_zero (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + 0 = m) : coexactL2Submodule o hpq = ⊥ := by
  rw [coexactL2Submodule_def, TauCeti.coexactForms_zero, Submodule.map_bot, ← SetLike.coe_set_eq,
    Submodule.topologicalClosure_coe, Submodule.bot_coe, closure_singleton]

/-- `coexactL2Submodule` is the `L²` closure of the image of `exactForms` under `toH ∘ ⋆_o`. -/
theorem coexactL2Submodule_eq_topologicalClosure_map_hodgeStar
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m) :
    coexactL2Submodule o hpq =
      ((TauCeti.exactForms I M q).map
        (TauCeti.toH o hpq ∘ₗ TauCeti.SmoothForm.hodgeStar o hqp)).topologicalClosure := by
  rw [coexactL2Submodule_def, ← TauCeti.SmoothForm.map_hodgeStar_exactForms o hqp hpq,
    Submodule.map_comp]

/-- Orthogonal projection onto `exactL2Submodule o hpq`. -/
def exactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    TauCeti.HodgeL2 o hpq →L[ℝ] TauCeti.HodgeL2 o hpq :=
  let _ := hasOrthogonalProjection_exactL2Submodule o hpq
  (exactL2Submodule o hpq).starProjection

/-- Orthogonal projection onto `coexactL2Submodule o hpq`. -/
def coexactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    TauCeti.HodgeL2 o hpq →L[ℝ] TauCeti.HodgeL2 o hpq :=
  let _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  (coexactL2Submodule o hpq).starProjection

/-- Values of `exactL2Proj` lie in `exactL2Submodule o hpq`. -/
theorem exactL2Proj_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : exactL2Proj o hpq w ∈ exactL2Submodule o hpq :=
  let _ := hasOrthogonalProjection_exactL2Submodule o hpq
  (exactL2Submodule o hpq).starProjection_apply_mem w

/-- Residual `w - exactL2Proj o hpq w` is orthogonal to `exactL2Submodule o hpq`. -/
theorem sub_exactL2Proj_mem_orthogonal (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    w - exactL2Proj o hpq w ∈ (exactL2Submodule o hpq)ᗮ :=
  let _ := hasOrthogonalProjection_exactL2Submodule o hpq
  (exactL2Submodule o hpq).sub_starProjection_mem_orthogonal w

theorem exactL2Proj_eq_self_iff (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : exactL2Proj o hpq w = w ↔ w ∈ exactL2Submodule o hpq :=
  let _ := hasOrthogonalProjection_exactL2Submodule o hpq
  (exactL2Submodule o hpq).starProjection_eq_self_iff

@[simp] theorem exactL2Proj_exactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    exactL2Proj o hpq (exactL2Proj o hpq w) = exactL2Proj o hpq w :=
  (exactL2Proj_eq_self_iff o hpq _).2 (exactL2Proj_mem o hpq w)

theorem exactL2Proj_eq_zero_iff (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : exactL2Proj o hpq w = 0 ↔ w ∈ (exactL2Submodule o hpq)ᗮ :=
  let _ := hasOrthogonalProjection_exactL2Submodule o hpq
  (exactL2Submodule o hpq).starProjection_apply_eq_zero_iff

/-- `exactL2Proj` is norm-nonincreasing. -/
theorem norm_exactL2Proj_le (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : ‖exactL2Proj o hpq w‖ ≤ ‖w‖ :=
  let _ := hasOrthogonalProjection_exactL2Submodule o hpq
  (exactL2Submodule o hpq).norm_starProjection_apply_le w

/-- Self-adjointness of `exactL2Proj`. -/
theorem inner_exactL2Proj_left (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (u v : TauCeti.HodgeL2 o hpq) : ⟪exactL2Proj o hpq u, v⟫ = ⟪u, exactL2Proj o hpq v⟫ :=
  let _ := hasOrthogonalProjection_exactL2Submodule o hpq
  inner_starProjection_left (exactL2Submodule o hpq) u v

/-- Values of `coexactL2Proj` lie in `coexactL2Submodule o hpq`. -/
theorem coexactL2Proj_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : coexactL2Proj o hpq w ∈ coexactL2Submodule o hpq :=
  let _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  (coexactL2Submodule o hpq).starProjection_apply_mem w

/-- Residual `w - coexactL2Proj o hpq w` is orthogonal to `coexactL2Submodule o hpq`. -/
theorem sub_coexactL2Proj_mem_orthogonal (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    w - coexactL2Proj o hpq w ∈ (coexactL2Submodule o hpq)ᗮ :=
  let _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  (coexactL2Submodule o hpq).sub_starProjection_mem_orthogonal w

theorem coexactL2Proj_eq_self_iff (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : coexactL2Proj o hpq w = w ↔ w ∈ coexactL2Submodule o hpq :=
  let _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  (coexactL2Submodule o hpq).starProjection_eq_self_iff

@[simp] theorem coexactL2Proj_coexactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    coexactL2Proj o hpq (coexactL2Proj o hpq w) = coexactL2Proj o hpq w :=
  (coexactL2Proj_eq_self_iff o hpq _).2 (coexactL2Proj_mem o hpq w)

theorem coexactL2Proj_eq_zero_iff (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : coexactL2Proj o hpq w = 0 ↔ w ∈ (coexactL2Submodule o hpq)ᗮ :=
  let _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  (coexactL2Submodule o hpq).starProjection_apply_eq_zero_iff

/-- `coexactL2Proj` is norm-nonincreasing. -/
theorem norm_coexactL2Proj_le (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : ‖coexactL2Proj o hpq w‖ ≤ ‖w‖ :=
  let _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  (coexactL2Submodule o hpq).norm_starProjection_apply_le w

/-- Self-adjointness of `coexactL2Proj`. -/
theorem inner_coexactL2Proj_left (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (u v : TauCeti.HodgeL2 o hpq) : ⟪coexactL2Proj o hpq u, v⟫ = ⟪u, coexactL2Proj o hpq v⟫ :=
  let _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  inner_starProjection_left (coexactL2Submodule o hpq) u v

section ClosedBoundarylessHarmonic

variable [BoundarylessManifold I M] [T2Space M]

/-- `harmonicL2Submodule o hpq` is finite-dimensional over `ℝ`. -/
theorem finite_harmonicL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) : Module.Finite ℝ (harmonicL2Submodule o hpq) :=
  have _ := TauCeti.finite_harmonicForms o hpq
  Module.Finite.map _ _

/-- `harmonicL2Submodule o hpq` is closed in `TauCeti.HodgeL2 o hpq`. -/
theorem isClosed_harmonicL2Submodule (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) : IsClosed (harmonicL2Submodule o hpq : Set (TauCeti.HodgeL2 o hpq)) :=
  have _ := finite_harmonicL2Submodule o hpq
  Submodule.isClosed_of_finiteDimensional (harmonicL2Submodule o hpq)

/-- `harmonicL2Submodule` coincides with its topological closure. -/
@[simp] theorem harmonicL2Submodule_topologicalClosure
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (harmonicL2Submodule o hpq).topologicalClosure = harmonicL2Submodule o hpq := by
  rw [← SetLike.coe_set_eq, Submodule.topologicalClosure_coe,
    (isClosed_harmonicL2Submodule o hpq).closure_eq]

/-- `harmonicL2Submodule` admits an orthogonal projection in `TauCeti.HodgeL2 o hpq`. -/
theorem hasOrthogonalProjection_harmonicL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (harmonicL2Submodule o hpq).HasOrthogonalProjection :=
  have _ : CompleteSpace (harmonicL2Submodule o hpq) :=
    (isClosed_harmonicL2Submodule o hpq).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := harmonicL2Submodule o hpq)

/-- Orthogonal projection onto `harmonicL2Submodule o hpq`. -/
def harmonicL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    TauCeti.HodgeL2 o hpq →L[ℝ] TauCeti.HodgeL2 o hpq :=
  let _ := hasOrthogonalProjection_harmonicL2Submodule o hpq
  (harmonicL2Submodule o hpq).starProjection

/-- Values of `harmonicL2Proj` lie in `harmonicL2Submodule o hpq`. -/
theorem harmonicL2Proj_mem (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : harmonicL2Proj o hpq w ∈ harmonicL2Submodule o hpq :=
  let _ := hasOrthogonalProjection_harmonicL2Submodule o hpq
  (harmonicL2Submodule o hpq).starProjection_apply_mem w

/-- Residual `w - harmonicL2Proj o hpq w` is orthogonal to `harmonicL2Submodule o hpq`. -/
theorem sub_harmonicL2Proj_mem_orthogonal (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    w - harmonicL2Proj o hpq w ∈ (harmonicL2Submodule o hpq)ᗮ :=
  let _ := hasOrthogonalProjection_harmonicL2Submodule o hpq
  (harmonicL2Submodule o hpq).sub_starProjection_mem_orthogonal w

theorem harmonicL2Proj_eq_self_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    harmonicL2Proj o hpq w = w ↔ w ∈ harmonicL2Submodule o hpq :=
  let _ := hasOrthogonalProjection_harmonicL2Submodule o hpq
  (harmonicL2Submodule o hpq).starProjection_eq_self_iff

@[simp] theorem harmonicL2Proj_harmonicL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    harmonicL2Proj o hpq (harmonicL2Proj o hpq w) = harmonicL2Proj o hpq w :=
  (harmonicL2Proj_eq_self_iff o hpq _).2 (harmonicL2Proj_mem o hpq w)

theorem harmonicL2Proj_eq_zero_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    harmonicL2Proj o hpq w = 0 ↔ w ∈ (harmonicL2Submodule o hpq)ᗮ :=
  let _ := hasOrthogonalProjection_harmonicL2Submodule o hpq
  (harmonicL2Submodule o hpq).starProjection_apply_eq_zero_iff

/-- `harmonicL2Proj` is norm-nonincreasing. -/
theorem norm_harmonicL2Proj_le (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (w : TauCeti.HodgeL2 o hpq) : ‖harmonicL2Proj o hpq w‖ ≤ ‖w‖ :=
  let _ := hasOrthogonalProjection_harmonicL2Submodule o hpq
  (harmonicL2Submodule o hpq).norm_starProjection_apply_le w

/-- Self-adjointness of `harmonicL2Proj`. -/
theorem inner_harmonicL2Proj_left (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (u v : TauCeti.HodgeL2 o hpq) :
    ⟪harmonicL2Proj o hpq u, v⟫ = ⟪u, harmonicL2Proj o hpq v⟫ :=
  let _ := hasOrthogonalProjection_harmonicL2Submodule o hpq
  inner_starProjection_left (harmonicL2Submodule o hpq) u v

end ClosedBoundarylessHarmonic

end Submodules

/-! ### Section 2: Pairwise `L²` Orthogonality -/

section Orthogonality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m p q : ℕ} [NeZero m]

/-- Hilbert inner product on `TauCeti.toH` agrees with `TauCeti.SmoothForm.hodgeL2Inner`. -/
theorem inner_toH_eq_hodgeL2Inner (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (α β : TauCeti.SmoothForm I M ℝ p) :
    ⟪TauCeti.toH o hpq α, TauCeti.toH o hpq β⟫ =
      TauCeti.SmoothForm.hodgeL2Inner o hpq α β := by
  rw [TauCeti.inner_toH, TauCeti.hodgeInner_def, ← TauCeti.SmoothForm.hodgeL2Inner_apply]

variable [BoundarylessManifold I M] [T2Space M]

/-- Harmonic and exact `L²` forms are orthogonal (`ℋ^p_{L²} ⊥ B^p_{L²}`). -/
theorem inner_eq_zero_of_mem_harmonic_of_mem_exact
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) {u v : TauCeti.HodgeL2 o hpq}
    (hu : u ∈ harmonicL2Submodule o hpq) (hv : v ∈ exactL2Submodule o hpq) : ⟪u, v⟫ = 0 := by
  obtain ⟨α, hα, rfl⟩ := (mem_harmonicL2Submodule_iff o hpq u).1 hu
  have hs : ∀ y ∈ (TauCeti.exactForms I M p).map (TauCeti.toH o hpq),
      ⟪y, TauCeti.toH o hpq α⟫ = 0 := by
    rintro _ ⟨β, hβ, rfl⟩
    rw [inner_toH_eq_hodgeL2Inner, TauCeti.SmoothForm.hodgeL2Inner_comm]
    exact TauCeti.SmoothForm.hodgeL2Inner_eq_zero_of_mem_harmonicForms_exactForms o hpq hα hβ
  rw [exactL2Submodule_def] at hv; rw [real_inner_comm]
  exact (Submodule.orthogonal_closure' _ _).1 hs v hv

/-- Harmonic and coexact `L²` forms are orthogonal (`ℋ^p_{L²} ⊥ B^*_{p,L²}`). -/
theorem inner_eq_zero_of_mem_harmonic_of_mem_coexact
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) {u v : TauCeti.HodgeL2 o hpq}
    (hu : u ∈ harmonicL2Submodule o hpq) (hv : v ∈ coexactL2Submodule o hpq) : ⟪u, v⟫ = 0 := by
  obtain ⟨α, hα, rfl⟩ := (mem_harmonicL2Submodule_iff o hpq u).1 hu
  have hs : ∀ y ∈ (TauCeti.coexactForms o hpq).map (TauCeti.toH o hpq),
      ⟪y, TauCeti.toH o hpq α⟫ = 0 := by
    rintro _ ⟨β, hβ, rfl⟩
    rw [inner_toH_eq_hodgeL2Inner, TauCeti.SmoothForm.hodgeL2Inner_comm]
    exact TauCeti.SmoothForm.hodgeL2Inner_eq_zero_of_mem_harmonicForms_coexactForms o hpq hα hβ
  rw [coexactL2Submodule_def] at hv; rw [real_inner_comm]
  exact (Submodule.orthogonal_closure' _ _).1 hs v hv

/-- Exact and coexact `L²` forms are orthogonal (`B^p_{L²} ⊥ B^*_{p,L²}`). -/
theorem inner_eq_zero_of_mem_exact_of_mem_coexact
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) {u v : TauCeti.HodgeL2 o hpq}
    (hu : u ∈ exactL2Submodule o hpq) (hv : v ∈ coexactL2Submodule o hpq) : ⟪u, v⟫ = 0 := by
  have hs : ∀ y ∈ (TauCeti.exactForms I M p).map (TauCeti.toH o hpq), ⟪y, v⟫ = 0 := by
    rintro _ ⟨α, hα, rfl⟩
    have hc : ∀ z ∈ (TauCeti.coexactForms o hpq).map (TauCeti.toH o hpq),
        ⟪z, TauCeti.toH o hpq α⟫ = 0 := by
      rintro _ ⟨β, hβ, rfl⟩
      rw [inner_toH_eq_hodgeL2Inner, TauCeti.SmoothForm.hodgeL2Inner_comm]
      exact TauCeti.SmoothForm.hodgeL2Inner_eq_zero_of_mem_exactForms_coexactForms o hpq hα hβ
    rw [coexactL2Submodule_def] at hv; rw [real_inner_comm]
    exact (Submodule.orthogonal_closure' _ _).1 hc v hv
  rw [exactL2Submodule_def] at hu; exact (Submodule.orthogonal_closure' _ _).1 hs u hu

/-- Submodule orthogonality `harmonicL2Submodule o hpq ⟂ exactL2Submodule o hpq`. -/
theorem isOrtho_harmonicL2Submodule_exactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    harmonicL2Submodule o hpq ⟂ exactL2Submodule o hpq :=
  Submodule.isOrtho_iff_inner_eq.2 fun _ hu _ hv ↦
    inner_eq_zero_of_mem_harmonic_of_mem_exact o hpq hu hv

/-- Submodule orthogonality `harmonicL2Submodule o hpq ⟂ coexactL2Submodule o hpq`. -/
theorem isOrtho_harmonicL2Submodule_coexactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    harmonicL2Submodule o hpq ⟂ coexactL2Submodule o hpq :=
  Submodule.isOrtho_iff_inner_eq.2 fun _ hu _ hv ↦
    inner_eq_zero_of_mem_harmonic_of_mem_coexact o hpq hu hv

/-- Submodule orthogonality `exactL2Submodule o hpq ⟂ coexactL2Submodule o hpq`. -/
theorem isOrtho_exactL2Submodule_coexactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    exactL2Submodule o hpq ⟂ coexactL2Submodule o hpq :=
  Submodule.isOrtho_iff_inner_eq.2 fun _ hu _ hv ↦
    inner_eq_zero_of_mem_exact_of_mem_coexact o hpq hu hv

/-- Disjointness of `harmonicL2Submodule o hpq` and `exactL2Submodule o hpq`. -/
theorem disjoint_harmonicL2Submodule_exactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    Disjoint (harmonicL2Submodule o hpq) (exactL2Submodule o hpq) :=
  (isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).disjoint

/-- Disjointness of `harmonicL2Submodule o hpq` and `coexactL2Submodule o hpq`. -/
theorem disjoint_harmonicL2Submodule_coexactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    Disjoint (harmonicL2Submodule o hpq) (coexactL2Submodule o hpq) :=
  (isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).disjoint

/-- Disjointness of `exactL2Submodule o hpq` and `coexactL2Submodule o hpq`. -/
theorem disjoint_exactL2Submodule_coexactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    Disjoint (exactL2Submodule o hpq) (coexactL2Submodule o hpq) :=
  (isOrtho_exactL2Submodule_coexactL2Submodule o hpq).disjoint

@[simp] theorem exactL2Proj_coexactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    exactL2Proj o hpq (coexactL2Proj o hpq w) = 0 :=
  (exactL2Proj_eq_zero_iff o hpq _).2 <|
    (isOrtho_exactL2Submodule_coexactL2Submodule o hpq).symm.le (coexactL2Proj_mem o hpq w)

@[simp] theorem exactL2Proj_harmonicL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    exactL2Proj o hpq (harmonicL2Proj o hpq w) = 0 :=
  (exactL2Proj_eq_zero_iff o hpq _).2 <|
    (isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).le (harmonicL2Proj_mem o hpq w)

@[simp] theorem coexactL2Proj_exactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    coexactL2Proj o hpq (exactL2Proj o hpq w) = 0 :=
  (coexactL2Proj_eq_zero_iff o hpq _).2 <|
    (isOrtho_exactL2Submodule_coexactL2Submodule o hpq).le (exactL2Proj_mem o hpq w)

@[simp] theorem coexactL2Proj_harmonicL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    coexactL2Proj o hpq (harmonicL2Proj o hpq w) = 0 :=
  (coexactL2Proj_eq_zero_iff o hpq _).2 <|
    (isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).le (harmonicL2Proj_mem o hpq w)

@[simp] theorem harmonicL2Proj_exactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    harmonicL2Proj o hpq (exactL2Proj o hpq w) = 0 :=
  (harmonicL2Proj_eq_zero_iff o hpq _).2 <|
    (isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).symm.le (exactL2Proj_mem o hpq w)

@[simp] theorem harmonicL2Proj_coexactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    harmonicL2Proj o hpq (coexactL2Proj o hpq w) = 0 :=
  (harmonicL2Proj_eq_zero_iff o hpq _).2 <|
    (isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).symm.le (coexactL2Proj_mem o hpq w)

end Orthogonality

/-! ### Section 3: `L²` Hodge Orthogonal Decomposition and Complement Structure -/

section HodgeDecomposition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {m p q : ℕ} [NeZero m]

private lemma inner_sub_two_eq_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Submodule ℝ X} {a b c u : X} (ha : a ∈ Kᗮ) (hb : b ∈ Kᗮ) (hc : c ∈ Kᗮ) (hu : u ∈ K) :
    ⟪a - b - c, u⟫ = 0 := by
  rw [inner_sub_left, inner_sub_left, Submodule.inner_left_of_mem_orthogonal hu ha,
    Submodule.inner_left_of_mem_orthogonal hu hb,
    Submodule.inner_left_of_mem_orthogonal hu hc, sub_zero, sub_zero]

private lemma residual_inner_toH_eq_zero (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) (α : TauCeti.SmoothForm I M ℝ p) :
    ⟪w - (exactL2Proj o hpq w + coexactL2Proj o hpq w + harmonicL2Proj o hpq w),
      TauCeti.toH o hpq α⟫ = 0 := by
  let r := w - (exactL2Proj o hpq w + coexactL2Proj o hpq w + harmonicL2Proj o hpq w)
  have hr_ex : ∀ u ∈ exactL2Submodule o hpq, ⟪r, u⟫ = 0 := fun u hu ↦ by
    rw [show r = (w - exactL2Proj o hpq w) - coexactL2Proj o hpq w - harmonicL2Proj o hpq w by
      dsimp only [r]; abel]
    exact inner_sub_two_eq_zero (sub_exactL2Proj_mem_orthogonal o hpq w)
      ((isOrtho_exactL2Submodule_coexactL2Submodule o hpq).symm.le (coexactL2Proj_mem o hpq w))
      ((isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).le (harmonicL2Proj_mem o hpq w)) hu
  have hr_coex : ∀ u ∈ coexactL2Submodule o hpq, ⟪r, u⟫ = 0 := fun u hu ↦ by
    rw [show r = (w - coexactL2Proj o hpq w) - exactL2Proj o hpq w - harmonicL2Proj o hpq w by
      dsimp only [r]; abel]
    exact inner_sub_two_eq_zero (sub_coexactL2Proj_mem_orthogonal o hpq w)
      ((isOrtho_exactL2Submodule_coexactL2Submodule o hpq).le (exactL2Proj_mem o hpq w))
      ((isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).le (harmonicL2Proj_mem o hpq w)) hu
  have hr_harm : ∀ u ∈ harmonicL2Submodule o hpq, ⟪r, u⟫ = 0 := fun u hu ↦ by
    rw [show r = (w - harmonicL2Proj o hpq w) - exactL2Proj o hpq w - coexactL2Proj o hpq w by
      dsimp only [r]; abel]
    exact inner_sub_two_eq_zero (sub_harmonicL2Proj_mem_orthogonal o hpq w)
      ((isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).symm.le (exactL2Proj_mem o hpq w))
      ((isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).symm.le
        (coexactL2Proj_mem o hpq w)) hu
  let hd := TauCeti.hodgeDecomposition_sup_eq_top o hpq
  conv_lhs => rw [← TauCeti.hodgeHarmonicProj_add_exact_add_coexact o hpq hd α]
  rw [map_add, map_add, inner_add_right, inner_add_right,
    hr_harm _ (toH_mem_harmonicL2Submodule o hpq
      (TauCeti.hodgeHarmonicProj_mem_harmonicForms o hpq hd α)),
    hr_ex _ (toH_mem_exactL2Submodule o hpq (TauCeti.hodgeExactProj_mem_exactForms o hpq hd α)),
    hr_coex _ (toH_mem_coexactL2Submodule o hpq
      (TauCeti.hodgeCoexactProj_mem_coexactForms o hpq hd α)), zero_add, zero_add]

/-- Every `w ∈ TauCeti.HodgeL2 o hpq` splits into its exact, coexact, and harmonic projections. -/
theorem exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    exactL2Proj o hpq w + coexactL2Proj o hpq w + harmonicL2Proj o hpq w = w := by
  let r := w - (exactL2Proj o hpq w + coexactL2Proj o hpq w + harmonicL2Proj o hpq w)
  have hdense : ∀ u : TauCeti.HodgeL2 o hpq, ⟪r, u⟫ = 0 := fun u ↦
    (TauCeti.denseRange_toH o hpq).induction_on u
      (isClosed_eq (by fun_prop) continuous_const) (residual_inner_toH_eq_zero o hpq w)
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 (hdense r))).symm

/-- **`L²` Hodge decomposition**: `B^p_{L²}(M) ⊔ B^*_{p,L²}(M) ⊔ ℋ^p_{L²}(M) = L² Ω^p(M)`. -/
theorem l2HodgeDecomposition_sup_eq_top
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    exactL2Submodule o hpq ⊔ coexactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq = ⊤ := by
  rw [eq_top_iff]; intro w _
  rw [← exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (exactL2Proj_mem o hpq w) (coexactL2Proj_mem o hpq w))
    (harmonicL2Proj_mem o hpq w)

private lemma l2Hodge_components_eq_of_sum {o : TauCeti.Manifold.Orientation I M (Fin m)}
    {hpq : p + q = m} {w u v h : TauCeti.HodgeL2 o hpq}
    (hu : u ∈ exactL2Submodule o hpq) (hv : v ∈ coexactL2Submodule o hpq)
    (hh : h ∈ harmonicL2Submodule o hpq) (hsum : u + v + h = w) :
    u = exactL2Proj o hpq w ∧ v = coexactL2Proj o hpq w ∧ h = harmonicL2Proj o hpq w := by
  subst hsum; refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_add, (exactL2Proj_eq_self_iff o hpq u).2 hu,
      (exactL2Proj_eq_zero_iff o hpq v).2
        ((isOrtho_exactL2Submodule_coexactL2Submodule o hpq).symm.le hv),
      (exactL2Proj_eq_zero_iff o hpq h).2
        ((isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).le hh), add_zero, add_zero]
  · rw [map_add, map_add, (coexactL2Proj_eq_zero_iff o hpq u).2
      ((isOrtho_exactL2Submodule_coexactL2Submodule o hpq).le hu),
      (coexactL2Proj_eq_self_iff o hpq v).2 hv, (coexactL2Proj_eq_zero_iff o hpq h).2
        ((isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).le hh), zero_add, add_zero]
  · rw [map_add, map_add, (harmonicL2Proj_eq_zero_iff o hpq u).2
      ((isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).symm.le hu),
      (harmonicL2Proj_eq_zero_iff o hpq v).2
        ((isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).symm.le hv),
      (harmonicL2Proj_eq_self_iff o hpq h).2 hh, zero_add, zero_add]

/-- **Unique three-way `L²` Hodge orthogonal decomposition** of `w ∈ TauCeti.HodgeL2 o hpq`. -/
theorem existsUnique_l2HodgeDecomposition
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    ∃! t : exactL2Submodule o hpq × coexactL2Submodule o hpq × harmonicL2Submodule o hpq,
      (t.1 : TauCeti.HodgeL2 o hpq) + t.2.1 + t.2.2 = w := by
  refine ⟨(⟨exactL2Proj o hpq w, exactL2Proj_mem o hpq w⟩,
      ⟨coexactL2Proj o hpq w, coexactL2Proj_mem o hpq w⟩,
      ⟨harmonicL2Proj o hpq w, harmonicL2Proj_mem o hpq w⟩),
    exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := l2Hodge_components_eq_of_sum t.1.property t.2.1.property t.2.2.property ht
  exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))

/-- **Pythagorean `L²` Hodge norm identity**. -/
theorem norm_sq_eq_sum_l2HodgeProjections
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (w : TauCeti.HodgeL2 o hpq) :
    ‖w‖ ^ 2 =
      ‖exactL2Proj o hpq w‖ ^ 2 + ‖coexactL2Proj o hpq w‖ ^ 2 + ‖harmonicL2Proj o hpq w‖ ^ 2 := by
  have hec := inner_eq_zero_of_mem_exact_of_mem_coexact o hpq
    (exactL2Proj_mem o hpq w) (coexactL2Proj_mem o hpq w)
  have heh : ⟪exactL2Proj o hpq w, harmonicL2Proj o hpq w⟫ = 0 := (real_inner_comm _ _).trans <|
    inner_eq_zero_of_mem_harmonic_of_mem_exact o hpq
      (harmonicL2Proj_mem o hpq w) (exactL2Proj_mem o hpq w)
  have hch : ⟪coexactL2Proj o hpq w, harmonicL2Proj o hpq w⟫ = 0 := (real_inner_comm _ _).trans <|
    inner_eq_zero_of_mem_harmonic_of_mem_coexact o hpq
      (harmonicL2Proj_mem o hpq w) (coexactL2Proj_mem o hpq w)
  conv_lhs => rw [← exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w]
  rw [norm_add_sq_real, inner_add_left, heh, hch, add_zero, mul_zero, add_zero,
    norm_add_sq_real, hec, mul_zero, add_zero]

private lemma l2Hodge_components_toH (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (α : TauCeti.SmoothForm I M ℝ p) :
    let hd := TauCeti.hodgeDecomposition_sup_eq_top o hpq
    TauCeti.toH o hpq (TauCeti.hodgeExactProj o hpq hd α) =
        exactL2Proj o hpq (TauCeti.toH o hpq α) ∧
      TauCeti.toH o hpq (TauCeti.hodgeCoexactProj o hpq hd α) =
        coexactL2Proj o hpq (TauCeti.toH o hpq α) ∧
      TauCeti.toH o hpq (TauCeti.hodgeHarmonicProj o hpq hd α) =
        harmonicL2Proj o hpq (TauCeti.toH o hpq α) := by
  let hd := TauCeti.hodgeDecomposition_sup_eq_top o hpq
  refine l2Hodge_components_eq_of_sum
    (toH_mem_exactL2Submodule o hpq (TauCeti.hodgeExactProj_mem_exactForms o hpq hd α))
    (toH_mem_coexactL2Submodule o hpq (TauCeti.hodgeCoexactProj_mem_coexactForms o hpq hd α))
    (toH_mem_harmonicL2Submodule o hpq
      (TauCeti.hodgeHarmonicProj_mem_harmonicForms o hpq hd α)) ?_
  rw [← map_add, ← map_add]; congr 1
  (conv_rhs => rw [← TauCeti.hodgeHarmonicProj_add_exact_add_coexact o hpq hd α]); abel

/-- Compatibility of `exactL2Proj` with `TauCeti.hodgeExactProj`. -/
theorem exactL2Proj_toH (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (α : TauCeti.SmoothForm I M ℝ p) :
    exactL2Proj o hpq (TauCeti.toH o hpq α) = TauCeti.toH o hpq
      (TauCeti.hodgeExactProj o hpq (TauCeti.hodgeDecomposition_sup_eq_top o hpq) α) :=
  (l2Hodge_components_toH o hpq α).1.symm

/-- Compatibility of `coexactL2Proj` with `TauCeti.hodgeCoexactProj`. -/
theorem coexactL2Proj_toH (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (α : TauCeti.SmoothForm I M ℝ p) :
    coexactL2Proj o hpq (TauCeti.toH o hpq α) = TauCeti.toH o hpq
      (TauCeti.hodgeCoexactProj o hpq (TauCeti.hodgeDecomposition_sup_eq_top o hpq) α) :=
  (l2Hodge_components_toH o hpq α).2.1.symm

/-- Compatibility of `harmonicL2Proj` with `TauCeti.hodgeHarmonicProj`. -/
theorem harmonicL2Proj_toH (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    (α : TauCeti.SmoothForm I M ℝ p) :
    harmonicL2Proj o hpq (TauCeti.toH o hpq α) = TauCeti.toH o hpq
      (TauCeti.hodgeHarmonicProj o hpq (TauCeti.hodgeDecomposition_sup_eq_top o hpq) α) :=
  (l2Hodge_components_toH o hpq α).2.2.symm

/-- A smooth `p`-form lies in `exactL2Submodule` iff it is smooth-exact. -/
@[simp] theorem toH_mem_exactL2Submodule_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (α : TauCeti.SmoothForm I M ℝ p) :
    TauCeti.toH o hpq α ∈ exactL2Submodule o hpq ↔ α ∈ TauCeti.exactForms I M p := by
  refine ⟨fun h ↦ ?_, toH_mem_exactL2Submodule o hpq⟩
  have hproj := (exactL2Proj_eq_self_iff o hpq _).2 h
  rw [exactL2Proj_toH] at hproj; rw [← TauCeti.toH_injective o hpq hproj]
  exact TauCeti.hodgeExactProj_mem_exactForms o hpq
    (TauCeti.hodgeDecomposition_sup_eq_top o hpq) α

/-- A smooth `p`-form lies in `coexactL2Submodule` iff it is smooth-coexact. -/
@[simp] theorem toH_mem_coexactL2Submodule_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (α : TauCeti.SmoothForm I M ℝ p) :
    TauCeti.toH o hpq α ∈ coexactL2Submodule o hpq ↔ α ∈ TauCeti.coexactForms o hpq := by
  refine ⟨fun h ↦ ?_, toH_mem_coexactL2Submodule o hpq⟩
  have hproj := (coexactL2Proj_eq_self_iff o hpq _).2 h
  rw [coexactL2Proj_toH] at hproj; rw [← TauCeti.toH_injective o hpq hproj]
  exact TauCeti.hodgeCoexactProj_mem_coexactForms o hpq
    (TauCeti.hodgeDecomposition_sup_eq_top o hpq) α

/-- Orthogonal complement of `coexactL2Submodule`: `(B^*_{p,L²})ᗮ = B^p_{L²} ⊔ ℋ^p_{L²}`. -/
theorem orthogonal_coexactL2Submodule_eq_exact_sup_harmonic
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (coexactL2Submodule o hpq)ᗮ = exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le
    (isOrtho_exactL2Submodule_coexactL2Submodule o hpq).le
    (isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).le)
  have hs := exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w
  rw [(coexactL2Proj_eq_zero_iff o hpq w).2 hw, add_zero] at hs; rw [← hs]
  exact Submodule.add_mem_sup (exactL2Proj_mem o hpq w) (harmonicL2Proj_mem o hpq w)

/-- Orthogonal complement of `exactL2Submodule`: `(B^p_{L²})ᗮ = B^*_{p,L²} ⊔ ℋ^p_{L²}`. -/
theorem orthogonal_exactL2Submodule_eq_coexact_sup_harmonic
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (exactL2Submodule o hpq)ᗮ = coexactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le
    (isOrtho_exactL2Submodule_coexactL2Submodule o hpq).symm.le
    (isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).le)
  have hs := exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w
  rw [(exactL2Proj_eq_zero_iff o hpq w).2 hw, zero_add] at hs; rw [← hs]
  exact Submodule.add_mem_sup (coexactL2Proj_mem o hpq w) (harmonicL2Proj_mem o hpq w)

/-- Orthogonal complement of `harmonicL2Submodule`: `(ℋ^p_{L²})ᗮ = B^p_{L²} ⊔ B^*_{p,L²}`. -/
theorem orthogonal_harmonicL2Submodule_eq_exact_sup_coexact
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (harmonicL2Submodule o hpq)ᗮ = exactL2Submodule o hpq ⊔ coexactL2Submodule o hpq := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le
    (isOrtho_harmonicL2Submodule_exactL2Submodule o hpq).symm.le
    (isOrtho_harmonicL2Submodule_coexactL2Submodule o hpq).symm.le)
  have hs := exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w
  rw [(harmonicL2Proj_eq_zero_iff o hpq w).2 hw, add_zero] at hs; rw [← hs]
  exact Submodule.add_mem_sup (exactL2Proj_mem o hpq w) (coexactL2Proj_mem o hpq w)

/-- `exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq` is closed in `TauCeti.HodgeL2 o hpq`. -/
theorem isClosed_exactL2Submodule_sup_harmonicL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    IsClosed ((exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq :
      Submodule ℝ (TauCeti.HodgeL2 o hpq)) : Set (TauCeti.HodgeL2 o hpq)) :=
  (orthogonal_coexactL2Submodule_eq_exact_sup_harmonic o hpq) ▸
    (coexactL2Submodule o hpq).isClosed_orthogonal

/-- `coexactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq` is closed. -/
theorem isClosed_coexactL2Submodule_sup_harmonicL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    IsClosed ((coexactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq :
      Submodule ℝ (TauCeti.HodgeL2 o hpq)) : Set (TauCeti.HodgeL2 o hpq)) :=
  (orthogonal_exactL2Submodule_eq_coexact_sup_harmonic o hpq) ▸
    (exactL2Submodule o hpq).isClosed_orthogonal

/-- `exactL2Submodule o hpq ⊔ coexactL2Submodule o hpq` is closed. -/
theorem isClosed_exactL2Submodule_sup_coexactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    IsClosed ((exactL2Submodule o hpq ⊔ coexactL2Submodule o hpq :
      Submodule ℝ (TauCeti.HodgeL2 o hpq)) : Set (TauCeti.HodgeL2 o hpq)) :=
  (orthogonal_harmonicL2Submodule_eq_exact_sup_coexact o hpq) ▸
    (harmonicL2Submodule o hpq).isClosed_orthogonal

/-- `exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_exactL2Submodule_sup_harmonicL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq).HasOrthogonalProjection :=
  (orthogonal_coexactL2Submodule_eq_exact_sup_harmonic o hpq) ▸
    coexactL2Submodule_orthogonal_projection o hpq

/-- Orthogonal complement of `exactL2Submodule ⊔ harmonicL2Submodule` is `coexactL2Submodule`. -/
theorem orthogonal_exact_sup_harmonic_eq_coexact
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    (exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq)ᗮ = coexactL2Submodule o hpq := by
  have _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  rw [← orthogonal_coexactL2Submodule_eq_exact_sup_harmonic o hpq,
    Submodule.orthogonal_orthogonal]

/-- Projection on `exactL2Submodule ⊔ harmonicL2Submodule` equals `exactL2Proj + harmonicL2Proj`.
-/
theorem starProjection_exactL2Submodule_sup_harmonicL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m)
    [(exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq).HasOrthogonalProjection]
    (w : TauCeti.HodgeL2 o hpq) :
    (exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq).starProjection w =
      exactL2Proj o hpq w + harmonicL2Proj o hpq w := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (K := exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq)
    (Submodule.add_mem_sup (exactL2Proj_mem o hpq w) (harmonicL2Proj_mem o hpq w)) ?_
  rw [orthogonal_exact_sup_harmonic_eq_coexact o hpq,
    show w - (exactL2Proj o hpq w + harmonicL2Proj o hpq w) = coexactL2Proj o hpq w by
      nth_rw 1 [← exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w]; abel]
  exact coexactL2Proj_mem o hpq w

/-- `exactL2Submodule ⊔ harmonicL2Submodule` and `coexactL2Submodule` are complementary. -/
theorem isCompl_exact_sup_harmonic_coexact
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) :
    IsCompl (exactL2Submodule o hpq ⊔ harmonicL2Submodule o hpq) (coexactL2Submodule o hpq) := by
  have _ := hasOrthogonalProjection_coexactL2Submodule o hpq
  rw [← orthogonal_coexactL2Submodule_eq_exact_sup_harmonic o hpq]
  exact (Submodule.isCompl_orthogonal (K := coexactL2Submodule o hpq)).symm

end HodgeDecomposition

/-! ### Section 4: Hilbert Hodge Star Invariance of `L²` Hodge Subspaces -/

section HodgeStarInvariance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m p q : ℕ} [NeZero m]

private lemma map_topologicalClosure_linearIsometryEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X ≃ₗᵢ[ℝ] Y) (S : Submodule ℝ X) :
    S.topologicalClosure.map (f.toLinearEquiv : X →ₗ[ℝ] Y) =
      (S.map (f.toLinearEquiv : X →ₗ[ℝ] Y)).topologicalClosure := by
  rw [← SetLike.coe_set_eq]
  change (f : X → Y) '' (S.topologicalClosure : Set X) =
    ((S.map (f.toLinearEquiv : X →ₗ[ℝ] Y)).topologicalClosure : Set Y)
  rw [Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe]
  exact f.toHomeomorph.image_closure (S : Set X)

private lemma comp_hodgeStarL2_toH
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m) :
    ((hodgeStarL2 o hpq hqp).toLinearEquiv :
        TauCeti.HodgeL2 o hpq →ₗ[ℝ] TauCeti.HodgeL2 o hqp) ∘ₗ TauCeti.toH o hpq =
      TauCeti.toH o hqp ∘ₗ TauCeti.SmoothForm.hodgeStar o hpq := by
  ext α; exact hodgeStarL2_toH o hpq hqp α

/-- The Hilbert Hodge star maps `exactL2Submodule o hpq` onto `coexactL2Submodule o hqp`. -/
theorem map_hodgeStarL2_exactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m) :
    (exactL2Submodule o hpq).map ((hodgeStarL2 o hpq hqp).toLinearEquiv :
      TauCeti.HodgeL2 o hpq →ₗ[ℝ] TauCeti.HodgeL2 o hqp) = coexactL2Submodule o hqp := by
  rw [exactL2Submodule_def, coexactL2Submodule_def, map_topologicalClosure_linearIsometryEquiv,
    ← Submodule.map_comp, comp_hodgeStarL2_toH, Submodule.map_comp,
    TauCeti.SmoothForm.map_hodgeStar_exactForms o hpq hqp]

/-- The Hilbert Hodge star maps `coexactL2Submodule o hpq` onto `exactL2Submodule o hqp`. -/
theorem map_hodgeStarL2_coexactL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m) :
    (coexactL2Submodule o hpq).map ((hodgeStarL2 o hpq hqp).toLinearEquiv :
      TauCeti.HodgeL2 o hpq →ₗ[ℝ] TauCeti.HodgeL2 o hqp) = exactL2Submodule o hqp := by
  rw [coexactL2Submodule_def, exactL2Submodule_def, map_topologicalClosure_linearIsometryEquiv,
    ← Submodule.map_comp, comp_hodgeStarL2_toH, Submodule.map_comp,
    TauCeti.SmoothForm.map_hodgeStar_coexactForms o hpq]

/-- The Hilbert Hodge star maps `harmonicL2Submodule o hpq` onto `harmonicL2Submodule o hqp`. -/
theorem map_hodgeStarL2_harmonicL2Submodule
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m) :
    (harmonicL2Submodule o hpq).map ((hodgeStarL2 o hpq hqp).toLinearEquiv :
      TauCeti.HodgeL2 o hpq →ₗ[ℝ] TauCeti.HodgeL2 o hqp) = harmonicL2Submodule o hqp := by
  rw [harmonicL2Submodule_def, harmonicL2Submodule_def, ← Submodule.map_comp,
    comp_hodgeStarL2_toH, Submodule.map_comp,
    TauCeti.SmoothForm.map_hodgeStar_harmonicForms o hpq hqp]

/-- An `L²` `p`-form is coexact iff it lies in the `hodgeStarL2`-image of `exactL2Submodule`. -/
theorem mem_coexactL2Submodule_iff_mem_map_hodgeStarL2
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m)
    (w : TauCeti.HodgeL2 o hpq) :
    w ∈ coexactL2Submodule o hpq ↔
      w ∈ (exactL2Submodule o hqp).map ((hodgeStarL2 o hqp hpq).toLinearEquiv :
        TauCeti.HodgeL2 o hqp →ₗ[ℝ] TauCeti.HodgeL2 o hpq) := by
  rw [map_hodgeStarL2_exactL2Submodule o hqp hpq]

theorem hodgeStarL2_mem_coexactL2Submodule_iff
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m)
    (w : TauCeti.HodgeL2 o hpq) :
    hodgeStarL2 o hpq hqp w ∈ coexactL2Submodule o hqp ↔ w ∈ exactL2Submodule o hpq := by
  rw [← map_hodgeStarL2_exactL2Submodule o hpq hqp, Submodule.mem_map]
  exact ⟨fun ⟨_, hu, h⟩ ↦ (hodgeStarL2 o hpq hqp).injective h ▸ hu, fun h ↦ ⟨w, h, rfl⟩⟩

theorem hodgeStarL2_mem_exactL2Submodule_iff
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m)
    (w : TauCeti.HodgeL2 o hpq) :
    hodgeStarL2 o hpq hqp w ∈ exactL2Submodule o hqp ↔ w ∈ coexactL2Submodule o hpq := by
  rw [← map_hodgeStarL2_coexactL2Submodule o hpq hqp, Submodule.mem_map]
  exact ⟨fun ⟨_, hu, h⟩ ↦ (hodgeStarL2 o hpq hqp).injective h ▸ hu, fun h ↦ ⟨w, h, rfl⟩⟩

theorem hodgeStarL2_mem_harmonicL2Submodule_iff
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m)
    (w : TauCeti.HodgeL2 o hpq) :
    hodgeStarL2 o hpq hqp w ∈ harmonicL2Submodule o hqp ↔ w ∈ harmonicL2Submodule o hpq := by
  rw [← map_hodgeStarL2_harmonicL2Submodule o hpq hqp, Submodule.mem_map]
  exact ⟨fun ⟨_, hu, h⟩ ↦ (hodgeStarL2 o hpq hqp).injective h ▸ hu, fun h ↦ ⟨w, h, rfl⟩⟩

section ClosedBoundarylessHodgeStarProj

variable [BoundarylessManifold I M] [T2Space M]

private lemma l2Hodge_components_hodgeStarL2
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hpq : p + q = m) (hqp : q + p = m)
    (w : TauCeti.HodgeL2 o hpq) :
    hodgeStarL2 o hpq hqp (coexactL2Proj o hpq w) =
        exactL2Proj o hqp (hodgeStarL2 o hpq hqp w) ∧
      hodgeStarL2 o hpq hqp (exactL2Proj o hpq w) =
        coexactL2Proj o hqp (hodgeStarL2 o hpq hqp w) ∧
      hodgeStarL2 o hpq hqp (harmonicL2Proj o hpq w) =
        harmonicL2Proj o hqp (hodgeStarL2 o hpq hqp w) := by
  refine l2Hodge_components_eq_of_sum
    ((hodgeStarL2_mem_exactL2Submodule_iff o hpq hqp _).2 (coexactL2Proj_mem o hpq w))
    ((hodgeStarL2_mem_coexactL2Submodule_iff o hpq hqp _).2 (exactL2Proj_mem o hpq w))
    ((hodgeStarL2_mem_harmonicL2Submodule_iff o hpq hqp _).2 (harmonicL2Proj_mem o hpq w)) ?_
  rw [← map_add, ← map_add]; congr 1
  (conv_rhs => rw [← exactL2Proj_add_coexactL2Proj_add_harmonicL2Proj o hpq w]); abel

/-- `hodgeStarL2` intertwines `harmonicL2Proj`. -/
theorem hodgeStarL2_harmonicL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (hqp : q + p = m) (w : TauCeti.HodgeL2 o hpq) :
    hodgeStarL2 o hpq hqp (harmonicL2Proj o hpq w) =
      harmonicL2Proj o hqp (hodgeStarL2 o hpq hqp w) :=
  (l2Hodge_components_hodgeStarL2 o hpq hqp w).2.2

/-- `hodgeStarL2` maps `exactL2Proj` to `coexactL2Proj`. -/
theorem hodgeStarL2_exactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (hqp : q + p = m) (w : TauCeti.HodgeL2 o hpq) :
    hodgeStarL2 o hpq hqp (exactL2Proj o hpq w) =
      coexactL2Proj o hqp (hodgeStarL2 o hpq hqp w) :=
  (l2Hodge_components_hodgeStarL2 o hpq hqp w).2.1

/-- `hodgeStarL2` maps `coexactL2Proj` to `exactL2Proj`. -/
theorem hodgeStarL2_coexactL2Proj (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hpq : p + q = m) (hqp : q + p = m) (w : TauCeti.HodgeL2 o hpq) :
    hodgeStarL2 o hpq hqp (coexactL2Proj o hpq w) =
      exactL2Proj o hqp (hodgeStarL2 o hpq hqp w) :=
  (l2Hodge_components_hodgeStarL2 o hpq hqp w).1

end ClosedBoundarylessHodgeStarProj

end HodgeStarInvariance

end DifferentialForm

end
