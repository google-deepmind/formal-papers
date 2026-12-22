module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Subspace Containing (SC) Derivative and Polyhedral Normal-Cone Calculus

This module develops graphical smoothness, the Gfrerer–Outrata Subspace Containing (SC) derivative
for set-valued mappings on finite-dimensional real inner product spaces, graph-inversion symmetry
for both SC derivatives and primal limiting normal cones, and the Poliquin–Rockafellar /
Gfrerer–Outrata polyhedral normal-cone calculus:

1. **Euclidean product-space subspace constructors**: `prodSubmoduleL2` and `swapSubmoduleL2` on
   `WithLp 2 (H × H)`, together with their membership characterizations, `finrank` formulas,
   orthogonality laws, and involution identities.
2. **Graphical smoothness, SC derivative, and graph inversion**: `IsGraphicallySmoothAt` and
   `scDerivative` (Gfrerer–Outrata 2022, Definitions 3.1 and 3.3), connection to
   `VariationalAnalysis.graphicalDeriv`, local neighborhood and translation invariance, and exact
   graph-inversion symmetries `mem_scDerivative_inv_iff` and
   `mem_innerLimitingNormalCone_graph_inv_iff`.
3. **Polyhedral cone exposed-face local affine structure**: for any polyhedral cone
   `K = {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}` and exposed face `F = K ∩ {d | ⟪v, d⟫_ℝ = 0}` with
   `v ∈ Optimization.polarCone K`, existence of a strict relative-interior pair `(x₀, v₀)` and a
   local neighborhood on which `SetValuedMap.graph (Optimization.normalCone K)` coincides with the
   affine subspace `(x₀, v₀) + (L_F × L_Fᗮ)` where `L_F = Submodule.span ℝ F`.
4. **Limiting normal cone and SC derivative formulas for polyhedral normal-cone mappings**:
   scaling the local affine structure yields `(prodSubmoduleL2 L_Fᗮ L_F) ⊆ N_{gph N_K}(0, 0)` and
   `prodSubmoduleL2 L_F L_Fᗮ ∈ scDerivative (Optimization.normalCone K) 0 0`, which lift via local
   reduction to the critical cone to any convex polyhedron `C` at `(xBar, zBar) ∈ gph N_C`
   (Poliquin–Rockafellar 1998, Proposition 4.4; Gfrerer–Outrata 2022, Example 3.29).
5. **Concrete witnesses**: positive and negative SC-derivative and limiting-normal-cone witnesses
   for `C = Set.Iic (0 : ℝ)` at `(0, 0)`.

## Main declarations

- `VariationalAnalysis.prodSubmoduleL2`, `VariationalAnalysis.swapSubmoduleL2`,
  `VariationalAnalysis.finrank_prodSubmoduleL2`, `VariationalAnalysis.orthogonal_prodSubmoduleL2`,
  `VariationalAnalysis.swapSubmoduleL2_prodSubmoduleL2`,
  `VariationalAnalysis.finrank_swapSubmoduleL2`.
- `VariationalAnalysis.IsGraphicallySmoothAt`, `VariationalAnalysis.scDerivative`,
  `VariationalAnalysis.mem_scDerivative_of_isGraphicallySmoothAt`,
  `VariationalAnalysis.scDerivative_congr_nhds`, `VariationalAnalysis.scDerivative_translate`,
  `VariationalAnalysis.mem_scDerivative_inv_iff`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_graph_inv_iff`.
- `VariationalAnalysis.exists_polyhedralCone_exposedFace_strictWitness`,
  `VariationalAnalysis.exists_polyhedralCone_exposedFace_local_normalCone_iff`,
  `VariationalAnalysis.prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone_cone`,
  `VariationalAnalysis.prodSubmoduleL2_mem_scDerivative_normalCone_cone`.
- `VariationalAnalysis.prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone`,
  `VariationalAnalysis.prodSubmoduleL2_mem_scDerivative_normalCone`.
- `VariationalAnalysis.prodSubmoduleL2_top_bot_mem_scDerivative_normalCone_Iic_zero`,
  `VariationalAnalysis.prodSubmoduleL2_bot_top_mem_scDerivative_normalCone_Iic_zero`,
  `VariationalAnalysis.prodSubmoduleL2_top_top_notMem_scDerivative_normalCone_Iic_zero`.

## References

* Tran T. A. Nghia, Nghia V. Vo, Khoa V. H. Vu, *Nonsmooth Newton methods with effective
  subspaces for polyhedral regularization*, arXiv:2511.16514 (2025) (source licensed under CC0
  1.0).
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace VariationalAnalysis

private lemma toLp_fst_snd {H : Type*} (p : WithLp 2 (H × H)) :
    WithLp.toLp 2 (p.fst, p.snd) = p := by
  rcases p with ⟨⟨a, b⟩⟩; rfl

/-! ### Euclidean Product-Space Subspace Constructors -/

section ProductSubspacesAlgebra

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The product of two submodules `L₁, L₂ : Submodule ℝ H` viewed as a submodule of the `L²`
product space `WithLp 2 (H × H)`. -/
def prodSubmoduleL2 (L₁ L₂ : Submodule ℝ H) : Submodule ℝ (WithLp 2 (H × H)) :=
  (L₁.prod L₂).comap (WithLp.linearEquiv 2 ℝ (H × H)).toLinearMap

/-- Definitional unfolding of `VariationalAnalysis.prodSubmoduleL2`. -/
theorem prodSubmoduleL2_def (L₁ L₂ : Submodule ℝ H) :
    prodSubmoduleL2 L₁ L₂ = (L₁.prod L₂).comap (WithLp.linearEquiv 2 ℝ (H × H)).toLinearMap := by
  rfl

/-- Membership characterization for `VariationalAnalysis.prodSubmoduleL2`. -/
@[simp, grind =]
theorem mem_prodSubmoduleL2_iff {L₁ L₂ : Submodule ℝ H} {p : WithLp 2 (H × H)} :
    p ∈ prodSubmoduleL2 L₁ L₂ ↔ p.fst ∈ L₁ ∧ p.snd ∈ L₂ := by
  rfl

/-- Carrier set characterization of `VariationalAnalysis.prodSubmoduleL2`. -/
theorem prodSubmoduleL2_eq_preimage (L₁ L₂ : Submodule ℝ H) :
    (prodSubmoduleL2 L₁ L₂ : Set (WithLp 2 (H × H))) =
      WithLp.ofLp ⁻¹' ((L₁ : Set H) ×ˢ (L₂ : Set H)) := by
  rfl

/-- Dimension formula for `VariationalAnalysis.prodSubmoduleL2` in a finite-dimensional space. -/
theorem finrank_prodSubmoduleL2 [Module.Finite ℝ H] (L₁ L₂ : Submodule ℝ H) :
    Module.finrank ℝ (prodSubmoduleL2 L₁ L₂) = Module.finrank ℝ L₁ + Module.finrank ℝ L₂ := by
  let e : prodSubmoduleL2 L₁ L₂ ≃ₗ[ℝ] L₁ × L₂ :=
    { toFun := fun p ↦ (⟨p.val.fst, p.property.1⟩, ⟨p.val.snd, p.property.2⟩)
      invFun := fun r ↦ ⟨WithLp.toLp 2 (r.1.val, r.2.val), ⟨r.1.property, r.2.property⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Subtype.ext (toLp_fst_snd p.val)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private def swapLinearEquivL2 : WithLp 2 (H × H) ≃ₗ[ℝ] WithLp 2 (H × H) :=
  ((WithLp.linearEquiv 2 ℝ (H × H)).trans (LinearEquiv.prodComm ℝ H H)).trans
    (WithLp.linearEquiv 2 ℝ (H × H)).symm

/-- The image (equivalently preimage) of a submodule `S : Submodule ℝ (WithLp 2 (H × H))` under
swapping the two coordinates of `WithLp 2 (H × H)`. -/
def swapSubmoduleL2 (S : Submodule ℝ (WithLp 2 (H × H))) : Submodule ℝ (WithLp 2 (H × H)) :=
  S.comap
    (((WithLp.linearEquiv 2 ℝ (H × H)).trans (LinearEquiv.prodComm ℝ H H)).trans
      (WithLp.linearEquiv 2 ℝ (H × H)).symm).toLinearMap

/-- Definitional unfolding of `VariationalAnalysis.swapSubmoduleL2`. -/
theorem swapSubmoduleL2_def (S : Submodule ℝ (WithLp 2 (H × H))) :
    swapSubmoduleL2 S =
      S.comap
        (((WithLp.linearEquiv 2 ℝ (H × H)).trans (LinearEquiv.prodComm ℝ H H)).trans
          (WithLp.linearEquiv 2 ℝ (H × H)).symm).toLinearMap := by
  rfl

/-- Membership characterization for `VariationalAnalysis.swapSubmoduleL2`. -/
@[simp, grind =]
theorem mem_swapSubmoduleL2_iff {S : Submodule ℝ (WithLp 2 (H × H))} {p : WithLp 2 (H × H)} :
    p ∈ swapSubmoduleL2 S ↔ WithLp.toLp 2 (p.snd, p.fst) ∈ S := by
  rfl

/-- Swapping coordinates reverses the factors of `VariationalAnalysis.prodSubmoduleL2`. -/
@[simp, grind =]
theorem swapSubmoduleL2_prodSubmoduleL2 (L₁ L₂ : Submodule ℝ H) :
    swapSubmoduleL2 (prodSubmoduleL2 L₁ L₂) = prodSubmoduleL2 L₂ L₁ := by
  ext p; simp [and_comm]

/-- `VariationalAnalysis.swapSubmoduleL2` is an involution. -/
@[simp, grind =]
theorem swapSubmoduleL2_swapSubmoduleL2 (S : Submodule ℝ (WithLp 2 (H × H))) :
    swapSubmoduleL2 (swapSubmoduleL2 S) = S := by
  ext p; simp [toLp_fst_snd]

/-- Swapping coordinates preserves submodule `finrank`. -/
theorem finrank_swapSubmoduleL2 (S : Submodule ℝ (WithLp 2 (H × H))) :
    Module.finrank ℝ (swapSubmoduleL2 S) = Module.finrank ℝ S :=
  LinearEquiv.finrank_eq
    { toFun := fun p ↦ ⟨WithLp.toLp 2 (p.val.snd, p.val.fst), p.property⟩
      invFun := fun q ↦ ⟨WithLp.toLp 2 (q.val.snd, q.val.fst), by
        simp [mem_swapSubmoduleL2_iff, toLp_fst_snd]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Subtype.ext (toLp_fst_snd p.val)
      right_inv := fun q ↦ Subtype.ext (toLp_fst_snd q.val) }

end ProductSubspacesAlgebra

section ProductSubspacesInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The orthogonal complement of `prodSubmoduleL2 L₁ L₂` in `WithLp 2 (H × H)` equals
`prodSubmoduleL2 L₁ᗮ L₂ᗮ`. -/
theorem orthogonal_prodSubmoduleL2 (L₁ L₂ : Submodule ℝ H) :
    (prodSubmoduleL2 L₁ L₂)ᗮ = prodSubmoduleL2 L₁ᗮ L₂ᗮ := by
  ext p
  simp only [Submodule.mem_orthogonal, mem_prodSubmoduleL2_iff]
  refine ⟨fun hp ↦ ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨h₁, h₂⟩ q ⟨hq₁, hq₂⟩ ↦ ?_⟩
  · simpa [WithLp.prod_inner_apply] using hp (WithLp.toLp 2 (u, (0 : H))) ⟨hu, L₂.zero_mem⟩
  · simpa [WithLp.prod_inner_apply] using hp (WithLp.toLp 2 ((0 : H), v)) ⟨L₁.zero_mem, hv⟩
  · rw [WithLp.prod_inner_apply]
    change ⟪q.fst, p.fst⟫_ℝ + ⟪q.snd, p.snd⟫_ℝ = 0
    rw [h₁ q.fst hq₁, h₂ q.snd hq₂, add_zero]

/-- In a finite-dimensional real inner product space `H`, `prodSubmoduleL2 L Lᗮ` has dimension
equal to `Module.finrank ℝ H`. -/
theorem finrank_prodSubmoduleL2_orthogonal [FiniteDimensional ℝ H] (L : Submodule ℝ H) :
    Module.finrank ℝ (prodSubmoduleL2 L Lᗮ) = Module.finrank ℝ H := by
  rw [finrank_prodSubmoduleL2, Submodule.finrank_add_finrank_orthogonal]

private def swapL2Isometry : WithLp 2 (H × H) ≃ₗᵢ[ℝ] WithLp 2 (H × H) where
  toLinearEquiv := swapLinearEquivL2
  norm_map' p := by
    change ‖WithLp.toLp 2 (p.snd, p.fst)‖ = ‖p‖
    simp [WithLp.prod_norm_eq_of_L2, add_comm]

private lemma starProjection_swapSubmoduleL2 [FiniteDimensional ℝ H]
    (S : Submodule ℝ (WithLp 2 (H × H))) :
    (swapSubmoduleL2 S).starProjection =
      ((swapL2Isometry (H := H)).toContinuousLinearEquiv :
          WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)).comp
        (S.starProjection.comp
          ((swapL2Isometry (H := H)).toContinuousLinearEquiv :
            WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))) := by
  let U := swapL2Isometry (H := H)
  have hinv : ∀ q : WithLp 2 (H × H), U (U q) = q := fun q ↦ toLp_fst_snd q
  ext p
  change (swapSubmoduleL2 S).starProjection p = U (S.starProjection (U p))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [mem_swapSubmoduleL2_iff]; change U (U (S.starProjection (U p))) ∈ S
    rw [hinv]; exact S.starProjection_apply_mem _
  · rw [← U.inner_map_map, map_sub, hinv]
    exact S.starProjection_inner_eq_zero (U p) (U w) hw

end ProductSubspacesInner

/-! ### Graphical Smoothness, SC Derivative, and Graph Inversion Symmetry -/

section GraphicalSmoothness

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]

/-- A set-valued map `F : H → Set H` is graphically smooth at `(x, y)` with tangent subspace
`S : Submodule ℝ (WithLp 2 (H × H))` (Gfrerer–Outrata 2022, Definition 3.1) if
`(x, y) ∈ SetValuedMap.graph F`, `Module.finrank ℝ S = Module.finrank ℝ H`, and `S` coincides with
the positive tangent cone to `SetValuedMap.graph F` at `(x, y)`. -/
def IsGraphicallySmoothAt (F : H → Set H) (x y : H)
    (S : Submodule ℝ (WithLp 2 (H × H))) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧
    Module.finrank ℝ S = Module.finrank ℝ H ∧
    (S : Set (WithLp 2 (H × H))) = WithLp.ofLp ⁻¹' posTangentConeAt (SetValuedMap.graph F) (x, y)

/-- Definitional unfolding of `VariationalAnalysis.IsGraphicallySmoothAt`. -/
theorem isGraphicallySmoothAt_def (F : H → Set H) (x y : H)
    (S : Submodule ℝ (WithLp 2 (H × H))) :
    IsGraphicallySmoothAt F x y S =
      ((x, y) ∈ SetValuedMap.graph F ∧
        Module.finrank ℝ S = Module.finrank ℝ H ∧
        (S : Set (WithLp 2 (H × H))) =
          WithLp.ofLp ⁻¹' posTangentConeAt (SetValuedMap.graph F) (x, y)) := by
  rfl

/-- Logical characterization of `VariationalAnalysis.IsGraphicallySmoothAt`. -/
@[simp, grind =]
theorem isGraphicallySmoothAt_iff {F : H → Set H} {x y : H}
    {S : Submodule ℝ (WithLp 2 (H × H))} :
    IsGraphicallySmoothAt F x y S ↔
      (x, y) ∈ SetValuedMap.graph F ∧
        Module.finrank ℝ S = Module.finrank ℝ H ∧
        (S : Set (WithLp 2 (H × H))) =
          WithLp.ofLp ⁻¹' posTangentConeAt (SetValuedMap.graph F) (x, y) := by
  rfl

/-- At a graphically smooth point `(x, y)` with tangent subspace `S`, the graphical derivative
`VariationalAnalysis.graphicalDeriv F x y` has graph equal to `S`. -/
theorem mem_graphicalDeriv_iff_of_isGraphicallySmoothAt {F : H → Set H} {x y u v : H}
    {S : Submodule ℝ (WithLp 2 (H × H))} (hS : IsGraphicallySmoothAt F x y S) :
    v ∈ graphicalDeriv F x y u ↔ WithLp.toLp 2 (u, v) ∈ S := by
  simpa [mem_graphicalDeriv_iff] using (Set.ext_iff.mp hS.2.2 (WithLp.toLp 2 (u, v))).symm

/-- Graph inversion preserves graphical smoothness, swapping the coordinates of the tangent
subspace via `VariationalAnalysis.swapSubmoduleL2`. -/
theorem isGraphicallySmoothAt_inv_iff {F : H → Set H} {x y : H}
    {S : Submodule ℝ (WithLp 2 (H × H))} :
    IsGraphicallySmoothAt (SetValuedMap.inv F) y x S ↔
      IsGraphicallySmoothAt F x y (swapSubmoduleL2 S) := by
  let e : (H × H) ≃L[ℝ] (H × H) := ContinuousLinearEquiv.prodComm ℝ H H
  have htan : posTangentConeAt (SetValuedMap.graph (SetValuedMap.inv F)) (y, x) =
      e ⁻¹' posTangentConeAt (SetValuedMap.graph F) (x, y) := by
    rw [show SetValuedMap.graph (SetValuedMap.inv F) = e ⁻¹' SetValuedMap.graph F from rfl,
      posTangentConeAt_preimage_continuousLinearEquiv]; rfl
  simp only [isGraphicallySmoothAt_iff, finrank_swapSubmoduleL2]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩) <;>
    · ext p; rcases p with ⟨⟨u, v⟩⟩
      simpa [mem_swapSubmoduleL2_iff, htan, e] using Set.ext_iff.mp hS (WithLp.toLp 2 (v, u))

end GraphicalSmoothness

section SCDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The Gfrerer–Outrata Subspace Containing (SC) derivative of `F : H → Set H` at `(x, y)`
(Gfrerer–Outrata 2022, Definition 3.3), consisting of all `dim H`-dimensional subspaces
`S : Submodule ℝ (WithLp 2 (H × H))` arising as orthogonal-projection limits of tangent subspaces
along sequences of graphically smooth points converging to `(x, y)`. -/
def scDerivative (F : H → Set H) (x y : H) : Set (Submodule ℝ (WithLp 2 (H × H))) :=
  {S : Submodule ℝ (WithLp 2 (H × H)) | Module.finrank ℝ S = Module.finrank ℝ H ∧
    ∃ (xk yk : ℕ → H) (Sk : ℕ → Submodule ℝ (WithLp 2 (H × H))),
      (∀ k, IsGraphicallySmoothAt F (xk k) (yk k) (Sk k)) ∧
        Tendsto xk atTop (𝓝 x) ∧ Tendsto yk atTop (𝓝 y) ∧
        Tendsto (fun k ↦ (Sk k).starProjection) atTop (𝓝 S.starProjection)}

/-- Definitional unfolding of `VariationalAnalysis.scDerivative`. -/
theorem scDerivative_def (F : H → Set H) (x y : H) :
    scDerivative F x y =
      {S : Submodule ℝ (WithLp 2 (H × H)) | Module.finrank ℝ S = Module.finrank ℝ H ∧
        ∃ (xk yk : ℕ → H) (Sk : ℕ → Submodule ℝ (WithLp 2 (H × H))),
          (∀ k, IsGraphicallySmoothAt F (xk k) (yk k) (Sk k)) ∧
            Tendsto xk atTop (𝓝 x) ∧ Tendsto yk atTop (𝓝 y) ∧
            Tendsto (fun k ↦ (Sk k).starProjection) atTop (𝓝 S.starProjection)} := by
  rfl

/-- Membership characterization for `VariationalAnalysis.scDerivative`. -/
@[simp, grind =]
theorem mem_scDerivative_iff {F : H → Set H} {x y : H} {S : Submodule ℝ (WithLp 2 (H × H))} :
    S ∈ scDerivative F x y ↔
      Module.finrank ℝ S = Module.finrank ℝ H ∧
        ∃ (xk yk : ℕ → H) (Sk : ℕ → Submodule ℝ (WithLp 2 (H × H))),
          (∀ k, IsGraphicallySmoothAt F (xk k) (yk k) (Sk k)) ∧
            Tendsto xk atTop (𝓝 x) ∧ Tendsto yk atTop (𝓝 y) ∧
            Tendsto (fun k ↦ (Sk k).starProjection) atTop (𝓝 S.starProjection) := by
  rfl

/-- Every tangent subspace at a graphically smooth point belongs to the SC derivative there. -/
theorem mem_scDerivative_of_isGraphicallySmoothAt {F : H → Set H} {x y : H}
    {S : Submodule ℝ (WithLp 2 (H × H))} (hS : IsGraphicallySmoothAt F x y S) :
    S ∈ scDerivative F x y :=
  ⟨hS.2.1, fun _ ↦ x, fun _ ↦ y, fun _ ↦ S, fun _ ↦ hS, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds⟩

private lemma posTangentConeAt_congr_nhds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] {s t : Set E} {p : E}
    (h : ∀ᶠ q in 𝓝 p, q ∈ s ↔ q ∈ t) :
    posTangentConeAt s p = posTangentConeAt t p :=
  tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.mpr h)

private lemma scDerivative_subset_of_eventually_iff {F G : H → Set H} {x y : H}
    (hFG : ∀ᶠ p in 𝓝 (x, y), p ∈ SetValuedMap.graph F ↔ p ∈ SetValuedMap.graph G) :
    scDerivative F x y ⊆ scDerivative G x y := by
  rintro S ⟨hdim, xk, yk, Sk, hsm, hxk, hyk, hproj⟩
  rcases mem_nhds_iff.mp hFG with ⟨U, hUsub, hUopen, hxyU⟩
  rcases eventually_atTop.mp ((hxk.prodMk_nhds hyk).eventually (hUopen.mem_nhds hxyU)) with ⟨N, hN⟩
  refine ⟨hdim, fun k ↦ xk (k + N), fun k ↦ yk (k + N), fun k ↦ Sk (k + N), fun k ↦ ?_,
    hxk.comp (tendsto_add_atTop_nat N), hyk.comp (tendsto_add_atTop_nat N),
    hproj.comp (tendsto_add_atTop_nat N)⟩
  have hkU : (xk (k + N), yk (k + N)) ∈ U := hN (k + N) (Nat.le_add_left N k)
  refine ⟨(hUsub hkU).mp (hsm (k + N)).1, (hsm (k + N)).2.1, ?_⟩
  rw [(hsm (k + N)).2.2,
    posTangentConeAt_congr_nhds (eventually_of_mem (hUopen.mem_nhds hkU) hUsub)]

/-- Local neighborhood invariance of `VariationalAnalysis.scDerivative`: if the graphs of `F` and
`G` coincide on a neighborhood of `(x, y)`, then `scDerivative F x y = scDerivative G x y`. -/
theorem scDerivative_congr_nhds {F G : H → Set H} {x y : H}
    (hFG : ∀ᶠ p in 𝓝 (x, y), p ∈ SetValuedMap.graph F ↔ p ∈ SetValuedMap.graph G) :
    scDerivative F x y = scDerivative G x y :=
  Subset.antisymm (scDerivative_subset_of_eventually_iff hFG)
    (scDerivative_subset_of_eventually_iff (hFG.mono fun _ h ↦ h.symm))

/-- Translation invariance of `VariationalAnalysis.scDerivative`: shifting the graph of `F` by
`(xBar, zBar)` shifts the SC derivative at `(xBar, zBar)` to `(0, 0)`. -/
theorem scDerivative_translate (F : H → Set H) (xBar zBar : H) :
    scDerivative (fun u ↦ {w | zBar + w ∈ F (xBar + u)}) 0 0 = scDerivative F xBar zBar := by
  let G : H → Set H := fun u ↦ {w | zBar + w ∈ F (xBar + u)}
  have hgraph : SetValuedMap.graph F = (· + (xBar, zBar)) '' SetValuedMap.graph G := by
    ext ⟨a, b⟩
    refine ⟨fun hab ↦ ⟨(a - xBar, b - zBar), ?_, by ext <;> simp⟩,
      fun ⟨⟨u, w⟩, huw, h⟩ ↦ ?_⟩
    · change zBar + (b - zBar) ∈ F (xBar + (a - xBar)); simpa [add_sub_cancel] using hab
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simpa [G, add_comm] using huw
  have hsm_iff : ∀ u w S, IsGraphicallySmoothAt G u w S ↔
      IsGraphicallySmoothAt F (xBar + u) (zBar + w) S := fun u w S ↦ by
    have htan : posTangentConeAt (SetValuedMap.graph F) (xBar + u, zBar + w) =
        posTangentConeAt (SetValuedMap.graph G) (u, w) := by
      rw [hgraph]
      simpa [add_comm] using posTangentConeAt_translate (SetValuedMap.graph G) (u, w) (xBar, zBar)
    simp only [isGraphicallySmoothAt_iff, htan]; exact and_congr Iff.rfl Iff.rfl
  ext S; simp only [mem_scDerivative_iff]
  refine and_congr Iff.rfl ⟨fun ⟨xk, yk, Sk, hsm, hxk, hyk, hp⟩ ↦
      ⟨fun k ↦ xBar + xk k, fun k ↦ zBar + yk k, Sk, fun k ↦ (hsm_iff _ _ _).mp (hsm k),
        by simpa using tendsto_const_nhds.add hxk, by simpa using tendsto_const_nhds.add hyk, hp⟩,
    fun ⟨xk, yk, Sk, hsm, hxk, hyk, hp⟩ ↦
      ⟨fun k ↦ xk k - xBar, fun k ↦ yk k - zBar, Sk,
        fun k ↦ by rw [hsm_iff, add_sub_cancel, add_sub_cancel]; exact hsm k,
        by simpa using hxk.sub (tendsto_const_nhds (x := xBar)),
        by simpa using hyk.sub (tendsto_const_nhds (x := zBar)), hp⟩⟩

private lemma tendsto_starProjection_swapSubmoduleL2
    {Sk : ℕ → Submodule ℝ (WithLp 2 (H × H))} {S : Submodule ℝ (WithLp 2 (H × H))}
    (hproj : Tendsto (fun k ↦ (Sk k).starProjection) atTop (𝓝 S.starProjection)) :
    Tendsto (fun k ↦ (swapSubmoduleL2 (Sk k)).starProjection) atTop
      (𝓝 (swapSubmoduleL2 S).starProjection) := by
  let U : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
    (swapL2Isometry (H := H)).toContinuousLinearEquiv
  have h1 : Tendsto (fun k ↦ (Sk k).starProjection.comp U) atTop (𝓝 (S.starProjection.comp U)) :=
    (((ContinuousLinearMap.compL ℝ (WithLp 2 (H × H)) (WithLp 2 (H × H))
      (WithLp 2 (H × H))).flip U).continuous.tendsto S.starProjection).comp hproj
  have h2 : Tendsto (fun k ↦ U.comp ((Sk k).starProjection.comp U)) atTop
      (𝓝 (U.comp (S.starProjection.comp U))) :=
    ((ContinuousLinearMap.compL ℝ (WithLp 2 (H × H)) (WithLp 2 (H × H))
      (WithLp 2 (H × H)) U).continuous.tendsto (S.starProjection.comp U)).comp h1
  simp_rw [starProjection_swapSubmoduleL2]
  exact h2

/-- Graph inversion symmetry for `VariationalAnalysis.scDerivative`: a subspace `S` lies in
`scDerivative (SetValuedMap.inv F) y x` if and only if `swapSubmoduleL2 S` lies in
`scDerivative F x y`. -/
theorem mem_scDerivative_inv_iff {F : H → Set H} {x y : H}
    {S : Submodule ℝ (WithLp 2 (H × H))} :
    S ∈ scDerivative (SetValuedMap.inv F) y x ↔ swapSubmoduleL2 S ∈ scDerivative F x y := by
  simp only [mem_scDerivative_iff, finrank_swapSubmoduleL2]
  refine and_congr Iff.rfl ⟨fun ⟨yk, xk, Sk, hsm, hyk, hxk, hp⟩ ↦
      ⟨xk, yk, fun k ↦ swapSubmoduleL2 (Sk k), fun k ↦ isGraphicallySmoothAt_inv_iff.mp (hsm k),
        hxk, hyk, tendsto_starProjection_swapSubmoduleL2 hp⟩,
    fun ⟨xk, yk, Sk, hsm, hxk, hyk, hp⟩ ↦
      ⟨yk, xk, fun k ↦ swapSubmoduleL2 (Sk k),
        fun k ↦ by rw [isGraphicallySmoothAt_inv_iff, swapSubmoduleL2_swapSubmoduleL2]; exact hsm k,
        hyk, hxk, by simpa only [swapSubmoduleL2_swapSubmoduleL2] using
          tendsto_starProjection_swapSubmoduleL2 hp⟩⟩

end SCDerivative

section GraphInversionNormals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma innerSL_comp_swapL2 (u v : H) :
    (innerSL ℝ (WithLp.toLp 2 (u, v))).comp
      (((swapL2Isometry (H := H)).toContinuousLinearEquiv.symm :
        WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))) =
      innerSL ℝ (WithLp.toLp 2 (v, u)) := by
  ext p
  change ⟪WithLp.toLp 2 (u, v), WithLp.toLp 2 (p.snd, p.fst)⟫_ℝ = ⟪WithLp.toLp 2 (v, u), p⟫_ℝ
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, add_comm]; rfl

/-- Graph inversion symmetry for `VariationalAnalysis.innerFrechetNormalCone`. -/
theorem mem_innerFrechetNormalCone_graph_inv_iff {F : H → Set H} {x y u v : H} :
    WithLp.toLp 2 (u, v) ∈
        innerFrechetNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph (SetValuedMap.inv F))
          (WithLp.toLp 2 (y, x)) ↔
      WithLp.toLp 2 (v, u) ∈
        innerFrechetNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph F)
          (WithLp.toLp 2 (x, y)) := by
  let e : WithLp 2 (H × H) ≃L[ℝ] WithLp 2 (H × H) :=
    (swapL2Isometry (H := H)).toContinuousLinearEquiv
  have hpre : WithLp.ofLp ⁻¹' SetValuedMap.graph (SetValuedMap.inv F) =
      e ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph F) := rfl
  rw [mem_innerFrechetNormalCone_iff, mem_innerFrechetNormalCone_iff, hpre,
    mem_frechetNormalCone_preimage_iff e, innerSL_comp_swapL2]; rfl

/-- Graph inversion symmetry for `VariationalAnalysis.innerLimitingNormalCone`. -/
theorem mem_innerLimitingNormalCone_graph_inv_iff {F : H → Set H} {x y u v : H} :
    WithLp.toLp 2 (u, v) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph (SetValuedMap.inv F))
          (WithLp.toLp 2 (y, x)) ↔
      WithLp.toLp 2 (v, u) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph F)
          (WithLp.toLp 2 (x, y)) := by
  let e : WithLp 2 (H × H) ≃L[ℝ] WithLp 2 (H × H) :=
    (swapL2Isometry (H := H)).toContinuousLinearEquiv
  have hpre : WithLp.ofLp ⁻¹' SetValuedMap.graph (SetValuedMap.inv F) =
      e ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph F) := rfl
  rw [mem_innerLimitingNormalCone_iff, mem_innerLimitingNormalCone_iff, hpre,
    mem_limitingNormalCone_preimage_iff e, innerSL_comp_swapL2]; rfl

private lemma innerLimitingNormalCone_congr_nhds_translate [CompleteSpace H]
    {S T : Set (WithLp 2 (H × H))} {p₀ : WithLp 2 (H × H)}
    (hST : ∀ᶠ q in 𝓝 (0 : WithLp 2 (H × H)), p₀ + q ∈ S ↔ q ∈ T) :
    innerLimitingNormalCone S p₀ = innerLimitingNormalCone T 0 := by
  rcases mem_nhds_iff.mp hST with ⟨U, hUsub, hUopen, h0U⟩
  have hfrech : ∀ q ∈ U, ∀ w : WithLp 2 (H × H),
      w ∈ innerFrechetNormalCone S (p₀ + q) ↔ w ∈ innerFrechetNormalCone T q := by
    intro q hqU w
    rcases Metric.isOpen_iff.mp hUopen q hqU with ⟨r, hr, hball⟩
    simp only [mem_innerFrechetNormalCone_iff_exists_pos]
    refine and_congr (hUsub hqU) (forall₂_congr fun ε _ ↦ ⟨fun ⟨δ, hδ, h⟩ ↦
        ⟨min δ r, lt_min hδ hr, fun y hyT hyn ↦ ?_⟩,
      fun ⟨δ, hδ, h⟩ ↦ ⟨min δ r, lt_min hδ hr, fun y hyS hyn ↦ ?_⟩⟩)
    · have hyU : y ∈ U := hball (by
        simpa [Metric.mem_ball, dist_eq_norm] using hyn.trans_le (min_le_right _ _))
      have hsub : (p₀ + y) - (p₀ + q) = y - q := by abel
      simpa [hsub] using
        h (p₀ + y) ((hUsub hyU).mpr hyT) (by rw [hsub]; exact hyn.trans_le (min_le_left _ _))
    · have hsub : (y - p₀) - q = y - (p₀ + q) := by abel
      have hyU : y - p₀ ∈ U := hball (by
        simpa [Metric.mem_ball, dist_eq_norm, hsub] using hyn.trans_le (min_le_right _ _))
      simpa [hsub] using h (y - p₀) ((hUsub hyU).mp (by simpa [add_sub_cancel] using hyS))
        (by rw [hsub]; exact hyn.trans_le (min_le_left _ _))
  ext w; simp only [mem_innerLimitingNormalCone_iff_exists_seq]
  refine ⟨fun ⟨uk, wk, _, huk, hwk, hm⟩ ↦ ?_, fun ⟨uk, wk, _, huk, hwk, hm⟩ ↦ ?_⟩
  · have hsh : Tendsto (fun k ↦ uk k - p₀) atTop (𝓝 0) := by
      simpa using huk.sub (tendsto_const_nhds (x := p₀))
    rcases eventually_atTop.mp (hsh.eventually (hUopen.mem_nhds h0U)) with ⟨N, hN⟩
    refine ⟨fun k ↦ uk (k + N) - p₀, fun k ↦ wk (k + N),
      fun k ↦ (hUsub (hN (k + N) (Nat.le_add_left N k))).mp
        (by simpa [add_sub_cancel] using (hm (k + N)).1),
      hsh.comp (tendsto_add_atTop_nat N), hwk.comp (tendsto_add_atTop_nat N),
      fun k ↦ (hfrech _ (hN (k + N) (Nat.le_add_left N k)) _).mp
        (by simpa [add_sub_cancel] using hm (k + N))⟩
  · rcases eventually_atTop.mp (huk.eventually (hUopen.mem_nhds h0U)) with ⟨N, hN⟩
    refine ⟨fun k ↦ p₀ + uk (k + N), fun k ↦ wk (k + N),
      fun k ↦ (hUsub (hN (k + N) (Nat.le_add_left N k))).mpr (hm (k + N)).1,
      by simpa using tendsto_const_nhds.add (huk.comp (tendsto_add_atTop_nat N)),
      hwk.comp (tendsto_add_atTop_nat N),
      fun k ↦ (hfrech _ (hN (k + N) (Nat.le_add_left N k)) _).mpr (hm (k + N))⟩

end GraphInversionNormals

/-! ### Polyhedral Cone Exposed-Face Local Affine Structure -/

section PolyhedralConeExposedFace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma exists_strict_slack_radius {ι : Type*} [Finite ι]
    (a : ι → H) (b : ι → ℝ) {x₀ : H} (I : Finset ι) (hstrict : ∀ i ∉ I, ⟪a i, x₀⟫_ℝ < b i) :
    ∃ δ > (0 : ℝ), ∀ x : H, ‖x - x₀‖ < δ → ∀ i ∉ I, ⟪a i, x⟫_ℝ < b i := by
  classical
  have := Fintype.ofFinite ι
  let out : Finset ι := Finset.univ \ I
  by_cases hout : out.Nonempty
  · let δ : ℝ := out.inf' hout fun i ↦ (b i - ⟪a i, x₀⟫_ℝ) / (‖a i‖ + 1)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hout).mpr fun i hi ↦
      div_pos (sub_pos.mpr (hstrict i (Finset.mem_sdiff.mp hi).2)) (by positivity)
    refine ⟨δ, hδ, fun x hx i hi ↦ ?_⟩
    have hle : δ ≤ (b i - ⟪a i, x₀⟫_ℝ) / (‖a i‖ + 1) :=
      Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
    have h1 : ‖a i‖ * ‖x - x₀‖ ≤ ‖a i‖ * ((b i - ⟪a i, x₀⟫_ℝ) / (‖a i‖ + 1)) :=
      mul_le_mul_of_nonneg_left (hx.le.trans hle) (norm_nonneg _)
    have h2 : ‖a i‖ * ((b i - ⟪a i, x₀⟫_ℝ) / (‖a i‖ + 1)) < b i - ⟪a i, x₀⟫_ℝ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sub_pos.mpr (hstrict i hi)]
    have hdec : ⟪a i, x⟫_ℝ = ⟪a i, x₀⟫_ℝ + ⟪a i, x - x₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith [real_inner_le_norm (a i) (x - x₀)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hout
    refine ⟨1, zero_lt_one, fun _ _ i hi ↦ False.elim ?_⟩
    have hmem : i ∈ out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hout] at hmem
    exact Finset.notMem_empty i hmem

private lemma exists_pos_forall_notMem_pointedCone {ι : Type*}
    (a : ι → H) (I : Finset ι) (v₀ : H) :
    ∃ δ > (0 : ℝ), ∀ S ∈ I.powerset, v₀ ∉ PointedCone.hull ℝ (a '' (S : Set ι)) →
      ∀ w : H, ‖w - v₀‖ < δ → w ∉ PointedCone.hull ℝ (a '' (S : Set ι)) := by
  classical
  let bad : Finset (Finset ι) :=
    I.powerset.filter fun S ↦ v₀ ∉ PointedCone.hull ℝ (a '' (S : Set ι))
  have hex : ∀ S : Finset ι, S ∈ bad →
      ∃ δ > (0 : ℝ), ∀ w : H, ‖w - v₀‖ < δ → w ∉ PointedCone.hull ℝ (a '' (S : Set ι)) := by
    intro S hS
    have hCfg : (PointedCone.hull ℝ (a '' (S : Set ι))).FG :=
      Submodule.fg_span (S.finite_toSet.image a)
    obtain ⟨f, hfC, hfv⟩ := hCfg.exists_cone_dual_nonneg_and_lt_zero (Finset.mem_filter.mp hS).2
    let fc : H →L[ℝ] ℝ := f.toContinuousLinearMap
    have hfv' : fc v₀ < 0 := hfv
    refine ⟨(-fc v₀) / (‖fc‖ + 1), div_pos (neg_pos.mpr hfv') (by positivity), fun w hw hwC ↦ ?_⟩
    have hfw' : 0 ≤ fc w := hfC w hwC
    have hdiff : fc w - fc v₀ ≤ ‖fc‖ * ‖w - v₀‖ := by
      rw [← map_sub]; exact (le_abs_self _).trans (fc.le_opNorm _)
    have hmul : ‖fc‖ * ‖w - v₀‖ < -fc v₀ := by
      have h1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg fc)
      have h2 : ‖fc‖ * ((-fc v₀) / (‖fc‖ + 1)) < -fc v₀ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [neg_pos.mpr hfv']
      exact h1.trans_lt h2
    linarith
  choose δ hδ hsep using hex
  by_cases hbad : bad.Nonempty
  · let δ₀ : ℝ := bad.attach.inf' (Finset.attach_nonempty_iff.mpr hbad) fun S ↦ δ S.val S.property
    refine ⟨δ₀, (Finset.lt_inf'_iff _).mpr fun S _ ↦ hδ S.val S.property, fun S hSI hvnot w hw ↦ ?_⟩
    have hS : S ∈ bad := Finset.mem_filter.mpr ⟨hSI, hvnot⟩
    exact hsep S hS w (hw.trans_le
      (Finset.inf'_le (fun T : {T // T ∈ bad} ↦ δ T.val T.property)
          (Finset.mem_attach bad ⟨S, hS⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    refine ⟨1, zero_lt_one, fun S hSI hvnot _ _ ↦ False.elim ?_⟩
    have hS : S ∈ bad := Finset.mem_filter.mpr ⟨hSI, hvnot⟩
    rw [hbad] at hS
    exact Finset.notMem_empty S hS

omit [FiniteDimensional ℝ H] in
private lemma sum_nonneg_mem_pointedCone {ι : Type*}
    (a : ι → H) (J : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∑ i ∈ J, c i • a i ∈ PointedCone.hull ℝ (a '' (J : Set ι)) :=
  Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ (⟨c i, hc i⟩ : Nonneg ℝ) (PointedCone.subset_hull ⟨i, hi, rfl⟩)

omit [FiniteDimensional ℝ H] in
private lemma inner_eq_zero_of_mem_pointedCone {ι : Type*} (a : ι → H) (J : Finset ι)
    {v x : H} (hv : v ∈ PointedCone.hull ℝ (a '' (J : Set ι)))
    (hx : ∀ i ∈ J, ⟪a i, x⟫_ℝ = 0) : ⟪v, x⟫_ℝ = 0 := by
  rw [show a '' (J : Set ι) = Set.range (fun j : J ↦ a j.val) by ext y; simp] at hv
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hv
  rw [← hμ, sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change ⟪(μ j : ℝ) • a j.val, x⟫_ℝ = 0
  rw [real_inner_smul_left, hx j.val j.property, mul_zero]

private lemma polyhedralCone_exposedFace_witness {m : ℕ} (a : Fin m → H)
    {v : H} (hv : v ∈ Optimization.polarCone {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0})
    (IF : Finset (Fin m))
    (hIF : ∀ i, i ∈ IF ↔
      ∀ x ∈ {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0} ∩ {d : H | ⟪v, d⟫_ℝ = 0}, ⟪a i, x⟫_ℝ = 0) :
    let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
    let F : Set H := K ∩ {d : H | ⟪v, d⟫_ℝ = 0}
    let L : Submodule ℝ H := Submodule.span ℝ F
    ∃ x₀ ∈ F,
      (∑ i ∈ IF, a i) ∈ Optimization.polarCone K ∩ (Lᗮ : Set H) ∧
      (∀ i ∈ IF, ⟪a i, x₀⟫_ℝ = 0) ∧
      (∀ i : Fin m, i ∉ IF → ⟪a i, x₀⟫_ℝ < 0) ∧
      (K ∩ {d : H | ⟪∑ i ∈ IF, a i, d⟫_ℝ = 0} = F) := by
  classical
  let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
  let F : Set H := K ∩ {d : H | ⟪v, d⟫_ℝ = 0}
  let L : Submodule ℝ H := Submodule.span ℝ F
  have hF0 : (0 : H) ∈ F := ⟨fun _ ↦ by simp, by simp⟩
  have hFadd : ∀ x ∈ F, ∀ y ∈ F, x + y ∈ F := fun x hx y hy ↦
    ⟨fun i ↦ by rw [inner_add_right]; linarith [hx.1 i, hy.1 i],
      by change ⟪v, x + y⟫_ℝ = 0; rw [inner_add_right, hx.2, hy.2, add_zero]⟩
  have hex : ∀ i : Fin m, ∃ x ∈ F, i ∉ IF → ⟪a i, x⟫_ℝ < 0 := fun i ↦ by
    by_cases hi : i ∈ IF
    · exact ⟨0, hF0, fun h ↦ absurd hi h⟩
    · have hnot : ¬ ∀ x ∈ F, ⟪a i, x⟫_ℝ = 0 := (hIF i).not.mp hi
      push Not at hnot; obtain ⟨x, hxF, hne⟩ := hnot
      exact ⟨x, hxF, fun _ ↦ lt_of_le_of_ne (hxF.1 i) hne⟩
  choose xi hxiF hxi_lt using hex
  let x₀ : H := ∑ i ∈ Finset.univ \ IF, xi i
  have hx₀F : x₀ ∈ F := by
    have hsum : ∀ s : Finset (Fin m), (∑ i ∈ s, xi i) ∈ F := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using hF0
      | @insert j s hj ih => rw [Finset.sum_insert hj]; exact hFadd _ (hxiF j) _ ih
    exact hsum (Finset.univ \ IF)
  have hx₀_lt : ∀ i : Fin m, i ∉ IF → ⟪a i, x₀⟫_ℝ < 0 := fun i hi ↦ by
    have hi_mem : i ∈ Finset.univ \ IF := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    rw [show x₀ = xi i + ∑ j ∈ (Finset.univ \ IF).erase i, xi j from
      (Finset.add_sum_erase _ _ hi_mem).symm, inner_add_right, inner_sum]
    have hrest : ∑ j ∈ (Finset.univ \ IF).erase i, ⟪a i, xi j⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ (hxiF j).1 i
    linarith [hxi_lt i hi]
  let v₀ : H := ∑ i ∈ IF, a i
  have hv₀_polar : v₀ ∈ Optimization.polarCone K := Optimization.mem_polarCone_iff.mpr fun y hy ↦ by
    rw [sum_inner]; exact Finset.sum_nonpos fun i _ ↦ hy i
  have hv₀_orth : v₀ ∈ Lᗮ := (Submodule.mem_orthogonal L _).mpr fun u hu ↦ by
    rw [real_inner_comm, sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hle : L ≤ (Submodule.span ℝ {a i})ᗮ := Submodule.span_le.mpr fun x hxF ↦
      (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mpr
        ((hIF i).mp hi x hxF)
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mp (hle hu)
  have hface : K ∩ {d : H | ⟪v₀, d⟫_ℝ = 0} = F := by
    ext d; refine ⟨fun ⟨hdK, hdv₀⟩ ↦ ⟨hdK, ?_⟩, fun hdF ↦ ⟨hdF.1, ?_⟩⟩
    · have hd_act : ∀ i ∈ IF, ⟪a i, d⟫_ℝ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hdK j).mp (by simpa [v₀, sum_inner] using hdv₀)
      obtain ⟨c, -, hc_inact, hv_eq⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero a
        (fun _ ↦ 0) hx₀F.1 fun y hy ↦ by
          rw [inner_sub_right, hx₀F.2, sub_zero]; exact (Optimization.mem_polarCone_iff.mp hv) y hy
      change ⟪v, d⟫_ℝ = 0
      rw [hv_eq, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ IF
      · rw [real_inner_smul_left, hd_act i hi, mul_zero]
      · rw [hc_inact i (hx₀_lt i hi), zero_smul, inner_zero_left]
    · change ⟪v₀, d⟫_ℝ = 0; rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi ↦ (hIF i).mp hi d hdF
  refine ⟨x₀, hx₀F, ⟨hv₀_polar, hv₀_orth⟩, fun i hi ↦ (hIF i).mp hi x₀ hx₀F, hx₀_lt, hface⟩

/-- **Strict relative-interior witness pair for an exposed face of a polyhedral cone.**
For `K = {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}` and any exposed face `F = K ∩ {d | ⟪v, d⟫_ℝ = 0}`
(`v ∈ Optimization.polarCone K`) with `L = Submodule.span ℝ F`, there exist `x₀ ∈ F` and
`v₀ ∈ Optimization.polarCone K ∩ Lᗮ` such that `⟪a i, x₀⟫_ℝ < 0` on every constraint not
vanishing identically on `F`, `⟪a i, x₀⟫_ℝ = 0` on active constraints, and
`K ∩ {d | ⟪v₀, d⟫_ℝ = 0} = F`. -/
theorem exists_polyhedralCone_exposedFace_strictWitness {m : ℕ} (a : Fin m → H)
    {v : H} (hv : v ∈ Optimization.polarCone {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}) :
    let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
    let F : Set H := K ∩ {d : H | ⟪v, d⟫_ℝ = 0}
    let L : Submodule ℝ H := Submodule.span ℝ F
    ∃ x₀ ∈ F, ∃ v₀ ∈ Optimization.polarCone K ∩ (Lᗮ : Set H),
      (∀ i : Fin m, (∀ x ∈ F, ⟪a i, x⟫_ℝ = 0) → ⟪a i, x₀⟫_ℝ = 0) ∧
      (∀ i : Fin m, ¬ (∀ x ∈ F, ⟪a i, x⟫_ℝ = 0) → ⟪a i, x₀⟫_ℝ < 0) ∧
      (K ∩ {d : H | ⟪v₀, d⟫_ℝ = 0} = F) := by
  classical
  let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
  let F : Set H := K ∩ {d : H | ⟪v, d⟫_ℝ = 0}
  let IF : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ x ∈ F, ⟪a i, x⟫_ℝ = 0
  obtain ⟨x₀, hx₀F, hv₀, -, hinact, hface⟩ :=
    polyhedralCone_exposedFace_witness a hv IF (fun i ↦ by simp [IF, K, F])
  exact ⟨x₀, hx₀F, _, hv₀, fun i hi ↦ hi x₀ hx₀F,
    fun i hi ↦ hinact i (by simpa [IF, K, F] using hi), hface⟩

/-- **Local affine structure of `gph N_K` near an exposed-face strict witness pair.**
For `K = {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}` and exposed face `F = K ∩ {d | ⟪v, d⟫_ℝ = 0}`
(`v ∈ Optimization.polarCone K`) with `L = Submodule.span ℝ F`, there exist `x₀ ∈ F`,
`v₀ ∈ Optimization.polarCone K ∩ Lᗮ`, and `δ > 0` such that for all `x, w` with `‖x - x₀‖ < δ`
and `‖w - v₀‖ < δ`, `w ∈ Optimization.normalCone K x ↔ x - x₀ ∈ L ∧ w - v₀ ∈ Lᗮ`. -/
theorem exists_polyhedralCone_exposedFace_local_normalCone_iff {m : ℕ} (a : Fin m → H)
    {v : H} (hv : v ∈ Optimization.polarCone {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}) :
    let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
    let F : Set H := K ∩ {d : H | ⟪v, d⟫_ℝ = 0}
    let L : Submodule ℝ H := Submodule.span ℝ F
    ∃ x₀ ∈ F, ∃ v₀ ∈ Optimization.polarCone K ∩ (Lᗮ : Set H), ∃ δ > (0 : ℝ),
      ∀ x w : H, ‖x - x₀‖ < δ → ‖w - v₀‖ < δ →
        (w ∈ Optimization.normalCone K x ↔ x - x₀ ∈ L ∧ w - v₀ ∈ Lᗮ) := by
  classical
  let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
  let F : Set H := K ∩ {d : H | ⟪v, d⟫_ℝ = 0}
  let L : Submodule ℝ H := Submodule.span ℝ F
  let IF : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ x ∈ F, ⟪a i, x⟫_ℝ = 0
  obtain ⟨x₀, hx₀F, ⟨hv₀_polar, hv₀_orth⟩, hx₀_eq, hx₀_lt, hface_eq⟩ :=
    polyhedralCone_exposedFace_witness a hv IF (fun i ↦ by simp [IF, K, F])
  let v₀ : H := ∑ i ∈ IF, a i
  obtain ⟨δ_inact, hδ_inact, h_inact⟩ := exists_strict_slack_radius a (fun _ ↦ 0) IF hx₀_lt
  have hL_eq : L = (Submodule.span ℝ (a '' (IF : Set (Fin m))))ᗮ := by
    ext d; rw [Submodule.mem_orthogonal]
    refine ⟨fun hd u hu ↦ ?_, fun hd ↦ ?_⟩
    · have hsub : Submodule.span ℝ (a '' (IF : Set (Fin m))) ≤ Lᗮ := Submodule.span_le.mpr <| by
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro y hyL
        have hle : L ≤ (Submodule.span ℝ {a i})ᗮ := Submodule.span_le.mpr fun x hxF ↦
          (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mpr
            ((Finset.mem_filter.mp hi).2 x hxF)
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).mp (hle hyL)
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp (hsub hu) d hd
    · have hd_act : ∀ i ∈ IF, ⟪a i, d⟫_ℝ = 0 := fun i hi ↦
        hd (a i) (Submodule.subset_span ⟨i, hi, rfl⟩)
      let t : ℝ := δ_inact / (2 * (‖d‖ + 1))
      have ht : 0 < t := div_pos hδ_inact (by positivity)
      have hnorm : ‖(x₀ + t • d) - x₀‖ < δ_inact := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
          show t * ‖d‖ = δ_inact * (‖d‖ / (2 * (‖d‖ + 1))) by ring]
        have h2 : ‖d‖ / (2 * (‖d‖ + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [norm_nonneg d]
        nlinarith
      have hmemF : x₀ + t • d ∈ F := by
        dsimp only [F, K]; rw [← hface_eq]
        exact ⟨fun i ↦ by
            by_cases hi : i ∈ IF
            · rw [inner_add_right, inner_smul_right, hx₀_eq i hi, hd_act i hi]; simp
            · exact (h_inact (x₀ + t • d) hnorm i hi).le,
          by change ⟪v₀, x₀ + t • d⟫_ℝ = 0; rw [sum_inner]
             exact Finset.sum_eq_zero fun i hi ↦ by
               rw [inner_add_right, inner_smul_right, hx₀_eq i hi, hd_act i hi]; simp⟩
      have hsubL : t • d ∈ L := by
        simpa [add_sub_cancel_left] using
          L.sub_mem (Submodule.subset_span hmemF) (Submodule.subset_span hx₀F)
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using L.smul_mem t⁻¹ hsubL
  have hL_orth_eq : Lᗮ = Submodule.span ℝ (a '' (IF : Set (Fin m))) := by
    rw [hL_eq, Submodule.orthogonal_orthogonal]
  let T : (IF → ℝ) →ₗ[ℝ] Lᗮ :=
    { toFun := fun c ↦ ⟨∑ j : IF, c j • a j.val, hL_orth_eq ▸ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j.val, j.property, rfl⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have hT_surj : LinearMap.range T = ⊤ := Submodule.eq_top_iff'.mpr fun ⟨z, hz⟩ ↦ by
    rw [hL_orth_eq,
      show a '' (IF : Set (Fin m)) = Set.range (fun j : IF ↦ a j.val) by ext y; simp] at hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨Slin, hTS⟩ := LinearMap.exists_rightInverse_of_surjective T hT_surj
  let Sclm : Lᗮ →L[ℝ] (IF → ℝ) := Slin.toContinuousLinearMap
  obtain ⟨δ_cone, hδ_cone, hsep⟩ := exists_pos_forall_notMem_pointedCone a IF v₀
  refine ⟨x₀, hx₀F, v₀, ⟨hv₀_polar, hv₀_orth⟩, min δ_inact (min (1 / (‖Sclm‖ + 1)) δ_cone),
    lt_min hδ_inact (lt_min (by positivity) hδ_cone), fun x w hx hw ↦ ?_⟩
  have hx_inact : ‖x - x₀‖ < δ_inact := hx.trans_le (min_le_left _ _)
  have hw_coeff : ‖w - v₀‖ < 1 / (‖Sclm‖ + 1) :=
    hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw_cone : ‖w - v₀‖ < δ_cone := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun hwN ↦ ?_, fun ⟨hxL, hwL⟩ ↦ ?_⟩
  · rw [Optimization.mem_normalCone_iff] at hwN
    obtain ⟨c, hc_nonneg, hc_inact, hw_eq⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero a (fun _ ↦ 0) hwN.1 hwN.2
    let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, x⟫_ℝ = 0
    have hJsub : J ⊆ IF := fun i hi ↦ by
      by_contra hni; linarith [h_inact x hx_inact i hni, (Finset.mem_filter.mp hi).2]
    have hw_sumJ : w = ∑ i ∈ J, c i • a i := by
      rw [hw_eq]
      refine (Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_).symm
      rw [hc_inact i (lt_of_le_of_ne (hwN.1 i) (by simpa [J] using hiJ)), zero_smul]
    have hv₀_coneJ : v₀ ∈ PointedCone.hull ℝ (a '' (J : Set (Fin m))) := by
      by_contra hnot
      exact hsep J (Finset.mem_powerset.mpr hJsub) hnot w hw_cone
        (hw_sumJ ▸ sum_nonneg_mem_pointedCone a J c hc_nonneg)
    have hxF : x ∈ F := by
      dsimp only [F, K]; rw [← hface_eq]
      exact ⟨hwN.1, inner_eq_zero_of_mem_pointedCone a J hv₀_coneJ
        fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
    have hwL : w ∈ Lᗮ := hL_orth_eq ▸ hw_sumJ ▸ Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, hJsub hi, rfl⟩)
    exact ⟨L.sub_mem (Submodule.subset_span hxF) (Submodule.subset_span hx₀F),
      Lᗮ.sub_mem hwL hv₀_orth⟩
  · have hx_act : ∀ i ∈ IF, ⟪a i, x⟫_ℝ = 0 := fun i hi ↦ by
      have hxL' : x - x₀ ∈ L := hxL
      rw [hL_eq] at hxL'
      have hdx : ⟪a i, x - x₀⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hxL' (a i) (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [show ⟪a i, x⟫_ℝ = ⟪a i, x₀⟫_ℝ + ⟪a i, x - x₀⟫_ℝ by rw [← inner_add_right, add_sub_cancel],
        hx₀_eq i hi, hdx, add_zero]
    let c : IF → ℝ := Sclm ⟨w - v₀, hwL⟩
    have hc_sum : ∑ j : IF, c j • a j.val = w - v₀ :=
      congrArg Subtype.val (LinearMap.congr_fun hTS ⟨w - v₀, hwL⟩)
    have hc_bound : ∀ j : IF, |c j| ≤ 1 := fun j ↦ by
      have h1 : |c j| ≤ ‖Sclm‖ * ‖w - v₀‖ :=
        (norm_le_pi_norm (Sclm ⟨w - v₀, hwL⟩) j).trans (Sclm.le_opNorm ⟨w - v₀, hwL⟩)
      have h2 : ‖Sclm‖ * ‖w - v₀‖ ≤ ‖Sclm‖ * (1 / (‖Sclm‖ + 1)) :=
        mul_le_mul_of_nonneg_left hw_coeff.le (norm_nonneg _)
      have h3 : ‖Sclm‖ * (1 / (‖Sclm‖ + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      exact h1.trans (h2.trans h3)
    have hw_rep : w = ∑ j : IF, (1 + c j) • a j.val := by
      calc w = (∑ j : IF, a j.val) + ∑ j : IF, c j • a j.val := by
            rw [Finset.sum_coe_sort IF a, hc_sum, add_sub_cancel]
        _ = ∑ j : IF, (1 + c j) • a j.val := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [add_smul, one_smul]
    refine Optimization.mem_normalCone_iff.mpr ⟨fun i ↦ ?_, fun y hyK ↦ ?_⟩
    · by_cases hi : i ∈ IF
      · rw [hx_act i hi]
      · exact (h_inact x hx_inact i hi).le
    · rw [hw_rep, sum_inner]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rw [real_inner_smul_left, inner_sub_right, hx_act j.val j.property, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(abs_le.mp (hc_bound j)).1]) (hyK j.val)

omit [FiniteDimensional ℝ H] in
private lemma mem_normalCone_cone_smul_iff {m : ℕ} (a : Fin m → H) {t : ℝ} (ht : 0 < t)
    {x w : H} :
    t • w ∈ Optimization.normalCone {u : H | ∀ i : Fin m, ⟪a i, u⟫_ℝ ≤ 0} (t • x) ↔
      w ∈ Optimization.normalCone {u : H | ∀ i : Fin m, ⟪a i, u⟫_ℝ ≤ 0} x := by
  simp only [Optimization.mem_normalCone_iff]
  have hx_iff : (∀ i, ⟪a i, t • x⟫_ℝ ≤ 0) ↔ ∀ i, ⟪a i, x⟫_ℝ ≤ 0 := forall_congr' fun i ↦ by
    rw [real_inner_smul_right]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h ht, fun h ↦ mul_nonpos_of_nonneg_of_nonpos ht.le h⟩
  refine and_congr hx_iff ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := h (t • y) fun i ↦ by
      rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht.le (hy i)
    rw [← smul_sub, real_inner_smul_left, real_inner_smul_right] at h1
    exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right h1 ht) ht
  · have h1 := h (t⁻¹ • y) fun i ↦ by
      rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (hy i)
    rw [show y - t • x = t • (t⁻¹ • y - x) by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul],
      real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (mul_nonpos_of_nonneg_of_nonpos ht.le h1)

omit [FiniteDimensional ℝ H] in
private lemma normalCone_cone_local_affine_scaled {m : ℕ} (a : Fin m → H)
    {L : Submodule ℝ H} {x₀ v₀ : H} {δ t : ℝ} (ht : 0 < t)
    (hloc : ∀ x w : H, ‖x - x₀‖ < δ → ‖w - v₀‖ < δ →
      (w ∈ Optimization.normalCone {u : H | ∀ i : Fin m, ⟪a i, u⟫_ℝ ≤ 0} x ↔
        x - x₀ ∈ L ∧ w - v₀ ∈ Lᗮ))
    {x w : H} (hx : ‖x - t • x₀‖ < t * δ) (hw : ‖w - t • v₀‖ < t * δ) :
    w ∈ Optimization.normalCone {u : H | ∀ i : Fin m, ⟪a i, u⟫_ℝ ≤ 0} x ↔
      x - t • x₀ ∈ L ∧ w - t • v₀ ∈ Lᗮ := by
  have hx' : ‖t⁻¹ • x - x₀‖ < δ := by
    rw [show t⁻¹ • x - x₀ = t⁻¹ • (x - t • x₀) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]; exact hx
  have hw' : ‖t⁻¹ • w - v₀‖ < δ := by
    rw [show t⁻¹ • w - v₀ = t⁻¹ • (w - t • v₀) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]; exact hw
  have hmem : w ∈ Optimization.normalCone {u : H | ∀ i : Fin m, ⟪a i, u⟫_ℝ ≤ 0} x ↔
      t⁻¹ • w ∈ Optimization.normalCone {u : H | ∀ i : Fin m, ⟪a i, u⟫_ℝ ≤ 0} (t⁻¹ • x) := by
    simpa [smul_smul, mul_inv_cancel₀ ht.ne'] using
      mem_normalCone_cone_smul_iff a ht (x := t⁻¹ • x) (w := t⁻¹ • w)
  rw [hmem, hloc _ _ hx' hw']
  refine ⟨fun ⟨h1, h2⟩ ↦
      ⟨by simpa [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne'] using L.smul_mem t h1,
       by simpa [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne'] using Lᗮ.smul_mem t h2⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨by simpa [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne'] using L.smul_mem t⁻¹ h1,
       by simpa [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne'] using Lᗮ.smul_mem t⁻¹ h2⟩⟩

/-- **Poliquin–Rockafellar limiting normal cone inclusion for a polyhedral cone.**
For `K = {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}` and any exposed face `F = K ∩ {d | ⟪v, d⟫_ℝ = 0}`
(`v ∈ Optimization.polarCone K`) with `L = Submodule.span ℝ F`, `prodSubmoduleL2 Lᗮ L` is
contained in
`innerLimitingNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph (Optimization.normalCone K)) 0`. -/
theorem prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone_cone
    {m : ℕ} (a : Fin m → H)
    {v : H} (hv : v ∈ Optimization.polarCone {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}) :
    (prodSubmoduleL2
        (Submodule.span ℝ ({x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0} ∩ {d : H | ⟪v, d⟫_ℝ = 0}))ᗮ
        (Submodule.span ℝ ({x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0} ∩ {d : H | ⟪v, d⟫_ℝ = 0})) :
      Set (WithLp 2 (H × H))) ⊆
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph
          (Optimization.normalCone {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0})) 0 := by
  let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
  let L : Submodule ℝ H := Submodule.span ℝ (K ∩ {d : H | ⟪v, d⟫_ℝ = 0})
  obtain ⟨x₀, _, v₀, _, δ, hδ, hloc⟩ :=
    exists_polyhedralCone_exposedFace_local_normalCone_iff a hv
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht : ∀ k, 0 < t k := fun _ ↦ by positivity
  let uk : ℕ → WithLp 2 (H × H) := fun k ↦ WithLp.toLp 2 (t k • x₀, t k • v₀)
  have huk_mem : ∀ k, uk k ∈ WithLp.ofLp ⁻¹' SetValuedMap.graph (Optimization.normalCone K) :=
    fun k ↦ (normalCone_cone_local_affine_scaled a (ht k) hloc
      (by simpa [uk] using mul_pos (ht k) hδ)
      (by simpa [uk] using mul_pos (ht k) hδ)).mpr ⟨by simp [uk], by simp [uk]⟩
  intro q hq
  rw [mem_innerLimitingNormalCone_iff_exists_seq]
  refine ⟨uk, fun _ ↦ q, huk_mem, ?_, tendsto_const_nhds, fun k ↦ ?_⟩
  · have htk : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k ↦ (t k • x₀, t k • v₀)) atTop (𝓝 ((0 : H), (0 : H))) := by
      simpa using (htk.smul (tendsto_const_nhds (x := x₀))).prodMk_nhds
        (htk.smul (tendsto_const_nhds (x := v₀)))
    have hcont := ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.tendsto (0, 0)).comp
      h1
    exact hcont
  · refine mem_innerFrechetNormalCone_iff_exists_pos.mpr
      ⟨huk_mem k, fun ε hε ↦ ⟨t k * δ, mul_pos (ht k) hδ, fun y hy hyn ↦ ?_⟩⟩
    obtain ⟨hy1, hy2⟩ := (normalCone_cone_local_affine_scaled a (ht k) hloc
      ((WithLp.norm_fst_le _ (y - uk k)).trans_lt hyn)
      ((WithLp.norm_snd_le _ (y - uk k)).trans_lt hyn)).mp hy
    have hq' : q ∈ (prodSubmoduleL2 L Lᗮ)ᗮ := by
      rw [orthogonal_prodSubmoduleL2, Submodule.orthogonal_orthogonal]; exact hq
    have horth : ⟪q, y - uk k⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hq' (y - uk k) ⟨hy1, hy2⟩
    rw [horth]; exact mul_nonneg hε.le (norm_nonneg _)

/-- **Gfrerer–Outrata SC derivative formula for the normal-cone mapping of a polyhedral cone.**
For `K = {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}` and any exposed face `F = K ∩ {d | ⟪v, d⟫_ℝ = 0}`
(`v ∈ Optimization.polarCone K`) with `L = Submodule.span ℝ F`, `prodSubmoduleL2 L Lᗮ` belongs to
`scDerivative (Optimization.normalCone K) 0 0`. -/
theorem prodSubmoduleL2_mem_scDerivative_normalCone_cone
    {m : ℕ} (a : Fin m → H)
    {v : H} (hv : v ∈ Optimization.polarCone {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}) :
    prodSubmoduleL2
        (Submodule.span ℝ ({x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0} ∩ {d : H | ⟪v, d⟫_ℝ = 0}))
        (Submodule.span ℝ ({x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0} ∩ {d : H | ⟪v, d⟫_ℝ = 0}))ᗮ ∈
      scDerivative (Optimization.normalCone {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}) 0 0 := by
  let K : Set H := {x : H | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ 0}
  let L : Submodule ℝ H := Submodule.span ℝ (K ∩ {d : H | ⟪v, d⟫_ℝ = 0})
  obtain ⟨x₀, _, v₀, _, δ, hδ, hloc⟩ :=
    exists_polyhedralCone_exposedFace_local_normalCone_iff a hv
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht : ∀ k, 0 < t k := fun _ ↦ by positivity
  have htk : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨finrank_prodSubmoduleL2_orthogonal L, fun k ↦ t k • x₀, fun k ↦ t k • v₀,
    fun _ ↦ prodSubmoduleL2 L Lᗮ, fun k ↦ ?_,
    by simpa using htk.smul (tendsto_const_nhds (x := x₀)),
    by simpa using htk.smul (tendsto_const_nhds (x := v₀)), tendsto_const_nhds⟩
  have hpt : (t k • x₀, t k • v₀) ∈ SetValuedMap.graph (Optimization.normalCone K) :=
    (normalCone_cone_local_affine_scaled a (ht k) hloc
      (by simpa using mul_pos (ht k) hδ) (by simpa using mul_pos (ht k) hδ)).mpr ⟨by simp, by simp⟩
  refine ⟨hpt, finrank_prodSubmoduleL2_orthogonal L, ?_⟩
  let A : Set (H × H) :=
    ((t k • x₀, t k • v₀) + ·) '' ((L.prod Lᗮ : Submodule ℝ (H × H)) : Set (H × H))
  have hloc_set : ∀ᶠ p in 𝓝 (t k • x₀, t k • v₀),
      p ∈ SetValuedMap.graph (Optimization.normalCone K) ↔ p ∈ A := by
    refine eventually_of_mem (Metric.ball_mem_nhds _ (mul_pos (ht k) hδ)) fun p hp ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp
    have hA : p ∈ A ↔ p.1 - t k • x₀ ∈ L ∧ p.2 - t k • v₀ ∈ Lᗮ :=
      ⟨fun ⟨q, hq, hEq⟩ ↦ by subst hEq; simpa [add_sub_cancel_left] using hq,
        fun ⟨h1, h2⟩ ↦ ⟨(p.1 - t k • x₀, p.2 - t k • v₀), ⟨h1, h2⟩, by ext <;> simp⟩⟩
    change p.2 ∈ Optimization.normalCone K p.1 ↔ p ∈ A
    rw [normalCone_cone_local_affine_scaled a (ht k) hloc hp.1 hp.2, hA]
  rw [posTangentConeAt_congr_nhds hloc_set, posTangentConeAt_add_left,
    posTangentConeAt_submodule_of_isClosed (L.prod Lᗮ)
      (Submodule.isClosed_of_finiteDimensional _) (L.prod Lᗮ).zero_mem]
  rfl

end PolyhedralConeExposedFace

/-! ### Lifting to General Convex Polyhedra -/

section ConvexPolyhedronLifting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma posTangentConeAt_halfspaceInter {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ)
    {xBar : H} (hxBar : ∀ i, ⟪a i, xBar⟫_ℝ ≤ b i) :
    posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar =
      {d : H | ∀ i, ⟪a i, xBar⟫_ℝ = b i → ⟪a i, d⟫_ℝ ≤ 0} := by
  classical
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar⟫_ℝ = b i
  ext d; refine ⟨fun hd i hi ↦ ?_, fun hd ↦ ?_⟩
  · rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hd with ⟨h, w, hhpos, -, hw, hmem⟩
    refine isClosed_Iic.mem_of_tendsto (((innerSL ℝ (a i)).continuous.tendsto d).comp hw)
      (Eventually.of_forall fun n ↦ ?_)
    have h1 := hmem n i; rw [inner_add_right, inner_smul_right, hi] at h1
    change ⟪a i, w n⟫_ℝ ≤ 0
    exact nonpos_of_mul_nonpos_right (by linarith) (hhpos n)
  · obtain ⟨δ, hδ, hslack⟩ := exists_strict_slack_radius a b I₀
      fun i hi ↦ lt_of_le_of_ne (hxBar i) (by simpa [I₀] using hi)
    let ε : ℝ := δ / (‖d‖ + 1)
    rw [mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun n ↦ ε / ((n : ℝ) + 1), fun _ ↦ d, fun _ ↦ by positivity,
      by simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := ε)).mul tendsto_one_div_add_atTop_nhds_zero_nat,
      tendsto_const_nhds, fun n i ↦ ?_⟩
    by_cases hi : i ∈ I₀
    · rw [inner_add_right, inner_smul_right, (Finset.mem_filter.mp hi).2]
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ ε / ((n : ℝ) + 1))
        (hd i (Finset.mem_filter.mp hi).2)]
    · have hnorm : ‖(xBar + (ε / ((n : ℝ) + 1)) • d) - xBar‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : ε / ((n : ℝ) + 1) ≤ ε := div_le_self (by positivity) (by linarith)
        have h2 : ε * ‖d‖ < δ := by
          dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg d)).trans_lt h2
      exact (hslack _ hnorm i hi).le

private lemma exists_linearIndependent_coord_bound {ι : Type*} [Finite ι] (g : ι → H) :
    ∃ M ≥ (0 : ℝ), ∀ (S : Finset ι), LinearIndependent ℝ (fun k : S ↦ g k.val) →
      ∀ (μ : ι → ℝ), ∀ k ∈ S, |μ k| ≤ M * ‖∑ j ∈ S, μ j • g j‖ := by
  classical
  have := Fintype.ofFinite ι
  let bound : Finset ι → ℝ := fun S ↦
    if hS : LinearIndependent ℝ (fun k : S ↦ g k.val) then
      ‖((Module.Basis.span hS).equivFun.toLinearMap).toContinuousLinearMap‖
    else 0
  have hbn : ∀ S, 0 ≤ bound S := fun S ↦ by dsimp only [bound]; split_ifs <;> positivity
  refine ⟨∑ S : Finset ι, bound S, Finset.sum_nonneg fun S _ ↦ hbn S, fun S hS μ k hk ↦ ?_⟩
  let b := Module.Basis.span hS
  let Φ := b.equivFun.toLinearMap.toContinuousLinearMap
  have hmem : ∑ j ∈ S, μ j • g j ∈ Submodule.span ℝ (Set.range (fun j : S ↦ g j.val)) :=
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (μ j) (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hval : (⟨∑ j ∈ S, μ j • g j, hmem⟩ : Submodule.span ℝ (Set.range (fun j : S ↦ g j.val))) =
      b.equivFun.symm (fun j : S ↦ μ j.val) := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    simp_rw [Submodule.coe_smul]
    rw [← Finset.sum_coe_sort S (fun j ↦ μ j • g j)]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg (μ j.val • ·) (congrArg Subtype.val (Module.Basis.span_apply hS j)).symm
  have hcoord : Φ ⟨∑ j ∈ S, μ j • g j, hmem⟩ = fun j : S ↦ μ j.val := by
    change b.equivFun _ = _; rw [hval, b.equivFun.apply_symm_apply]
  have hle : |μ k| ≤ bound S * ‖∑ j ∈ S, μ j • g j‖ := by
    have h1 : |μ k| = ‖Φ ⟨∑ j ∈ S, μ j • g j, hmem⟩ ⟨k, hk⟩‖ := by rw [hcoord]; rfl
    rw [show bound S = ‖Φ‖ by simp [bound, hS, Φ, b]]
    exact h1.le.trans ((norm_le_pi_norm _ ⟨k, hk⟩).trans (Φ.le_opNorm _))
  exact hle.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun T _ ↦ hbn T) (Finset.mem_univ S)) (norm_nonneg _))

private lemma criticalCone_eq_option_halfspace {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ)
    {xBar zBar : H}
    (hzBar : zBar ∈ Optimization.normalCone {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar) :
    let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar⟫_ℝ = b i
    let g : Option I₀ → H := fun j ↦ j.elim (-zBar) (fun i ↦ a i.val)
    posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0} =
      {d : H | ∀ j : Option I₀, ⟪g j, d⟫_ℝ ≤ 0} := by
  classical
  rw [Optimization.mem_normalCone_iff] at hzBar
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar⟫_ℝ = b i
  let g : Option I₀ → H := fun j ↦ j.elim (-zBar) (fun i ↦ a i.val)
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hz_eq⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a b hzBar.1 hzBar.2
  have hz_sum : zBar = ∑ i ∈ I₀, c₀ i • a i := by
    rw [hz_eq]
    refine (Finset.sum_subset (Finset.subset_univ I₀) fun i _ hi ↦ ?_).symm
    rw [hc₀_inact i (lt_of_le_of_ne (hzBar.1 i) (by simpa [I₀] using hi)), zero_smul]
  rw [posTangentConeAt_halfspaceInter a b hzBar.1]
  ext d; simp only [mem_inter_iff, mem_ofPred_eq, Option.forall]
  refine ⟨fun ⟨hd, hdz⟩ ↦ ⟨by change ⟪-zBar, d⟫_ℝ ≤ 0; rw [inner_neg_left, hdz, neg_zero],
      fun i ↦ hd i.val (Finset.mem_filter.mp i.property).2⟩,
    fun ⟨hneg, hd⟩ ↦ ⟨fun i hi ↦ hd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_⟩⟩
  have hle : ⟪zBar, d⟫_ℝ ≤ 0 := by
    rw [hz_sum, sum_inner]
    exact Finset.sum_nonpos fun i hi ↦ by
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (hc₀_nonneg i) (hd ⟨i, hi⟩)
  have hge : 0 ≤ ⟪zBar, d⟫_ℝ := by
    change ⟪-zBar, d⟫_ℝ ≤ 0 at hneg; rwa [inner_neg_left, neg_nonpos] at hneg
  linarith

private lemma exists_polyhedral_local_normalCone_eq_criticalCone {m : ℕ} (a : Fin m → H)
    (b : Fin m → ℝ) {xBar zBar : H}
    (hzBar : zBar ∈ Optimization.normalCone {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar) :
    let C : Set H := {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}
    let K : Set H := posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}
    ∃ η > (0 : ℝ), ∀ u w : H, ‖u‖ < η → ‖w‖ < η →
      (zBar + w ∈ Optimization.normalCone C (xBar + u) ↔ w ∈ Optimization.normalCone K u) := by
  classical
  let C : Set H := {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}
  let K : Set H := posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}
  have hzBar' := Optimization.mem_normalCone_iff.mp hzBar
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar⟫_ℝ = b i
  let g : Option I₀ → H := fun j ↦ j.elim (-zBar) (fun i ↦ a i.val)
  have htan : posTangentConeAt C xBar = {d : H | ∀ i ∈ I₀, ⟪a i, d⟫_ℝ ≤ 0} := by
    rw [posTangentConeAt_halfspaceInter a b hzBar'.1]; ext d; simp [I₀]
  have hK_eq : K = {d : H | ∀ j : Option I₀, ⟪g j, d⟫_ℝ ≤ 0} :=
    criticalCone_eq_option_halfspace a b hzBar
  obtain ⟨η₁, hη₁, h_inact⟩ := exists_strict_slack_radius a b I₀
    fun i hi ↦ lt_of_le_of_ne (hzBar'.1 i) (by simpa [I₀] using hi)
  obtain ⟨η₂, hη₂, hsep⟩ := exists_pos_forall_notMem_pointedCone a I₀ zBar
  obtain ⟨M, hM, hcoord⟩ := exists_linearIndependent_coord_bound g
  refine ⟨min η₁ (min η₂ (1 / (M + 1))),
    lt_min hη₁ (lt_min hη₂ (by positivity)), fun u w hu hw ↦ ?_⟩
  have hu₁ : ‖(xBar + u) - xBar‖ < η₁ := by simpa using hu.trans_le (min_le_left _ _)
  have hw₂ : ‖w‖ < η₂ := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw₃ : ‖w‖ < 1 / (M + 1) := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun hwC ↦ ?_, fun hwK ↦ ?_⟩
  · rw [Optimization.mem_normalCone_iff] at hwC
    obtain ⟨c, hc_nonneg, hc_inact, hzw_eq⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero a b hwC.1 hwC.2
    let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar + u⟫_ℝ = b i
    have hJsub : J ⊆ I₀ := fun i hi ↦ by
      by_contra hni; linarith [h_inact (xBar + u) hu₁ i hni, (Finset.mem_filter.mp hi).2]
    have hJu : ∀ i ∈ J, ⟪a i, u⟫_ℝ = 0 := fun i hi ↦ by
      have h1 := (Finset.mem_filter.mp hi).2; rw [inner_add_right] at h1
      linarith [(Finset.mem_filter.mp (hJsub hi)).2]
    have hzw_sumJ : zBar + w = ∑ i ∈ J, c i • a i := by
      rw [hzw_eq]
      refine (Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_).symm
      rw [hc_inact i (lt_of_le_of_ne (hwC.1 i) (by simpa [J] using hiJ)), zero_smul]
    have hz_coneJ : zBar ∈ PointedCone.hull ℝ (a '' (J : Set (Fin m))) := by
      by_contra hnot
      exact hsep J (Finset.mem_powerset.mpr hJsub) hnot (zBar + w) (by simpa using hw₂)
        (hzw_sumJ ▸ sum_nonneg_mem_pointedCone a J c hc_nonneg)
    have hzu : ⟪zBar, u⟫_ℝ = 0 := inner_eq_zero_of_mem_pointedCone a J hz_coneJ hJu
    have hu_tan : u ∈ posTangentConeAt C xBar := htan ▸ fun i hi ↦ by
      have h1 := hwC.1 i; rw [inner_add_right, (Finset.mem_filter.mp hi).2] at h1; linarith
    refine Optimization.mem_normalCone_iff.mpr ⟨⟨hu_tan, hzu⟩, fun d hd ↦ ?_⟩
    have hdI₀ : ∀ i ∈ I₀, ⟪a i, d⟫_ℝ ≤ 0 := by
      have hd1 : d ∈ posTangentConeAt C xBar := hd.1
      rw [htan] at hd1; exact hd1
    have hdz : ⟪zBar, d⟫_ℝ = 0 := hd.2
    have hzd : ⟪zBar, d - u⟫_ℝ = 0 := by rw [inner_sub_right, hdz, hzu, sub_self]
    have hinner : ⟪w, d - u⟫_ℝ = ⟪zBar + w, d - u⟫_ℝ := by
      rw [inner_add_left, hzd, zero_add]
    rw [hinner, hzw_sumJ, sum_inner]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, hJu i hi, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg i) (hdI₀ i (hJsub hi))
  · rw [Optimization.mem_normalCone_iff] at hwK
    have huI₀ : ∀ i ∈ I₀, ⟪a i, u⟫_ℝ ≤ 0 := by
      have hu1 : u ∈ posTangentConeAt C xBar := hwK.1.1
      rw [htan] at hu1; exact hu1
    have hu_g : ∀ j : Option I₀, ⟪g j, u⟫_ℝ ≤ 0 := by
      have huK : u ∈ K := hwK.1
      rw [hK_eq] at huK
      exact huK
    obtain ⟨c, hc_nonneg, hc_inact, hw_eq⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero g
      (fun _ ↦ 0) hu_g fun d hd ↦ by
        have hdK : d ∈ K := by rw [hK_eq]; exact hd
        exact hwK.2 d hdK
    obtain ⟨S, μ, hS_indep, hμ_nonneg, hμ_out, hμ_supp, hw_sumS⟩ :=
      TauCeti.exists_linearIndependent_nonneg_sum_eq hc_nonneg hw_eq
    have hlam_le : μ none ≤ 1 := by
      by_cases hnone : none ∈ S
      · have h1 : |μ none| ≤ M * ‖w‖ := by simpa [hw_sumS] using hcoord S hS_indep μ none hnone
        have h2 : M * ‖w‖ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hw₃.le hM
        have h3 : M * (1 / (M + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
        exact (le_abs_self _).trans (h1.trans (h2.trans h3))
      · rw [hμ_out none hnone]; exact zero_le_one
    have hw_split : zBar + w = (1 - μ none) • zBar + ∑ j ∈ S.erase none, μ j • g j := by
      by_cases hnone : none ∈ S
      · rw [hw_sumS, ← Finset.add_sum_erase S (fun j ↦ μ j • g j) hnone,
          show g none = -zBar from rfl, smul_neg, sub_smul, one_smul]; abel
      · rw [hw_sumS, hμ_out none hnone, sub_zero, one_smul, Finset.erase_eq_of_notMem hnone]
    refine Optimization.mem_normalCone_iff.mpr ⟨fun i ↦ ?_, fun y hyC ↦ ?_⟩
    · by_cases hi : i ∈ I₀
      · rw [inner_add_right, (Finset.mem_filter.mp hi).2]; linarith [huI₀ i hi]
      · exact (h_inact (xBar + u) hu₁ i hi).le
    · have hyz : ⟪zBar, y - (xBar + u)⟫_ℝ ≤ 0 := by
        rw [show y - (xBar + u) = (y - xBar) - u by abel, inner_sub_right, hwK.1.2, sub_zero]
        exact hzBar'.2 y hyC
      rw [hw_split, inner_add_left, real_inner_smul_left, sum_inner]
      have hterm2 : ∑ j ∈ S.erase none, ⟪μ j • g j, y - (xBar + u)⟫_ℝ ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        cases j with
        | none => exact absurd rfl (Finset.mem_erase.mp hj).1
        | some i =>
          rw [real_inner_smul_left]
          by_cases hμ0 : μ (some i) = 0
          · rw [hμ0, zero_mul]
          · have hact_u : ⟪a i.val, u⟫_ℝ = 0 := by
              by_contra hne
              exact hμ0 (hμ_supp (some i) (hc_inact (some i) (lt_of_le_of_ne
                  (huI₀ i.val i.property) hne)))
            have hle_y : ⟪a i.val, y - (xBar + u)⟫_ℝ ≤ 0 := by
              rw [inner_sub_right, inner_add_right,
                  (Finset.mem_filter.mp i.property).2, hact_u, add_zero]
              linarith [hyC i.val]
            exact mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg (some i)) hle_y
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - μ none) hyz]

/-- **Poliquin–Rockafellar limiting normal cone inclusion for a general convex polyhedron.**
For any convex polyhedron `C`, `(xBar, zBar)` with `zBar ∈ Optimization.normalCone C xBar`,
critical cone `K = posTangentConeAt C xBar ∩ {d | ⟪zBar, d⟫_ℝ = 0}`, and exposed face
`F = K ∩ {d | ⟪v, d⟫_ℝ = 0}` (`v ∈ Optimization.polarCone K`) with `L = Submodule.span ℝ F`,
`prodSubmoduleL2 Lᗮ L` is contained in
`innerLimitingNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph (Optimization.normalCone C))` at
`WithLp.toLp 2 (xBar, zBar)` (Poliquin–Rockafellar 1998, Proposition 4.4). -/
theorem prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone
    {C : Set H} (hC : TauCeti.IsConvexPolyhedron C)
    {xBar zBar : H} (hzBar : zBar ∈ Optimization.normalCone C xBar)
    {v : H}
    (hv : v ∈ Optimization.polarCone (posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0})) :
    (prodSubmoduleL2
        (Submodule.span ℝ
          ((posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}) ∩ {d : H | ⟪v, d⟫_ℝ = 0}))ᗮ
        (Submodule.span ℝ
          ((posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}) ∩ {d : H | ⟪v, d⟫_ℝ = 0})) :
      Set (WithLp 2 (H × H))) ⊆
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph (Optimization.normalCone C))
        (WithLp.toLp 2 (xBar, zBar)) := by
  classical
  obtain ⟨m, a, b, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar⟫_ℝ = b i
  let g : Option I₀ → H := fun j ↦ j.elim (-zBar) (fun i ↦ a i.val)
  let e : Fin (Fintype.card (Option I₀)) ≃ Option I₀ := (Fintype.equivFin (Option I₀)).symm
  have hKeq : posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0} =
      {d : H | ∀ j : Fin (Fintype.card (Option I₀)), ⟪g (e j), d⟫_ℝ ≤ 0} := by
    rw [criticalCone_eq_option_halfspace a b hzBar]
    ext d; exact ⟨fun h j ↦ h (e j), fun h j ↦ by simpa [e.apply_symm_apply] using h (e.symm j)⟩
  obtain ⟨η, hη, hloc⟩ := exists_polyhedral_local_normalCone_eq_criticalCone a b hzBar
  have hcongr :
      innerLimitingNormalCone
          (WithLp.ofLp ⁻¹'
            SetValuedMap.graph (Optimization.normalCone {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}))
          (WithLp.toLp 2 (xBar, zBar)) =
        innerLimitingNormalCone
          (WithLp.ofLp ⁻¹'
            SetValuedMap.graph
              (Optimization.normalCone
                (posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar ∩
                  {d : H | ⟪zBar, d⟫_ℝ = 0}))) 0 :=
    innerLimitingNormalCone_congr_nhds_translate <|
      eventually_of_mem (Metric.ball_mem_nhds 0 hη) fun q hq ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hq
        exact hloc q.fst q.snd
          ((WithLp.norm_fst_le _ q).trans_lt hq)
          ((WithLp.norm_snd_le _ q).trans_lt hq)
  rw [hcongr, hKeq]; rw [hKeq] at hv
  exact prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone_cone
    (fun j ↦ g (e j)) hv

/-- **Gfrerer–Outrata SC derivative formula for the normal-cone mapping of a convex polyhedron.**
For any convex polyhedron `C`, `(xBar, zBar)` with `zBar ∈ Optimization.normalCone C xBar`,
critical cone `K = posTangentConeAt C xBar ∩ {d | ⟪zBar, d⟫_ℝ = 0}`, and exposed face
`F = K ∩ {d | ⟪v, d⟫_ℝ = 0}` (`v ∈ Optimization.polarCone K`) with `L = Submodule.span ℝ F`,
`prodSubmoduleL2 L Lᗮ` belongs to `scDerivative (Optimization.normalCone C) xBar zBar`
(Gfrerer–Outrata 2022, Example 3.29). -/
theorem prodSubmoduleL2_mem_scDerivative_normalCone
    {C : Set H} (hC : TauCeti.IsConvexPolyhedron C)
    {xBar zBar : H} (hzBar : zBar ∈ Optimization.normalCone C xBar)
    {v : H}
    (hv : v ∈ Optimization.polarCone (posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0})) :
    prodSubmoduleL2
        (Submodule.span ℝ
          ((posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}) ∩ {d : H | ⟪v, d⟫_ℝ = 0}))
        (Submodule.span ℝ
          ((posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}) ∩ {d : H | ⟪v, d⟫_ℝ = 0}))ᗮ ∈
      scDerivative (Optimization.normalCone C) xBar zBar := by
  classical
  obtain ⟨m, a, b, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar⟫_ℝ = b i
  let g : Option I₀ → H := fun j ↦ j.elim (-zBar) (fun i ↦ a i.val)
  let e : Fin (Fintype.card (Option I₀)) ≃ Option I₀ := (Fintype.equivFin (Option I₀)).symm
  have hKeq : posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0} =
      {d : H | ∀ j : Fin (Fintype.card (Option I₀)), ⟪g (e j), d⟫_ℝ ≤ 0} := by
    rw [criticalCone_eq_option_halfspace a b hzBar]
    ext d; exact ⟨fun h j ↦ h (e j), fun h j ↦ by simpa [e.apply_symm_apply] using h (e.symm j)⟩
  obtain ⟨η, hη, hloc⟩ := exists_polyhedral_local_normalCone_eq_criticalCone a b hzBar
  have hsc : scDerivative (Optimization.normalCone {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}) xBar zBar =
      scDerivative
        (Optimization.normalCone
          (posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}))
        0 0 := by
    rw [← scDerivative_translate]
    exact scDerivative_congr_nhds <|
      eventually_of_mem (Metric.ball_mem_nhds (0 : H × H) hη) fun p hp ↦ by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hp
        exact hloc p.1 p.2 hp.1 hp.2
  rw [hsc, hKeq]; rw [hKeq] at hv
  exact prodSubmoduleL2_mem_scDerivative_normalCone_cone (fun j ↦ g (e j)) hv

end ConvexPolyhedronLifting

/-! ### Concrete Witnesses on the Nonpositive Half-Line -/

section ConcreteWitnesses

private lemma Iic_zero_eq_halfspace :
    Set.Iic (0 : ℝ) = {x : ℝ | ∀ _ : Fin 1, ⟪(1 : ℝ), x⟫_ℝ ≤ 0} := by
  ext x; simp

private lemma span_Iic_zero : Submodule.span ℝ (Set.Iic (0 : ℝ)) = ⊤ :=
  Submodule.eq_top_iff'.mpr fun x ↦ by
    simpa using Submodule.smul_mem _ (-x)
      (Submodule.subset_span (show (-1 : ℝ) ∈ Set.Iic (0 : ℝ) by norm_num))

private lemma Iic_zero_inter_orth_one :
    Set.Iic (0 : ℝ) ∩ {d : ℝ | ⟪(1 : ℝ), d⟫_ℝ = 0} = ({0} : Set ℝ) := by
  ext d; simp

/-- Concrete SC-derivative witness on `Set.Iic (0 : ℝ)` at `(0, 0)`: `prodSubmoduleL2 ⊤ ⊥` belongs
to `scDerivative (Optimization.normalCone (Set.Iic 0)) 0 0`. -/
theorem prodSubmoduleL2_top_bot_mem_scDerivative_normalCone_Iic_zero :
    prodSubmoduleL2 (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ) ∈
      scDerivative (Optimization.normalCone (Set.Iic (0 : ℝ))) 0 0 := by
  have h := prodSubmoduleL2_mem_scDerivative_normalCone_cone (fun _ : Fin 1 ↦ (1 : ℝ))
    (Optimization.zero_mem_polarCone _)
  rw [← Iic_zero_eq_halfspace] at h
  simpa [show Set.Iic (0 : ℝ) ∩ {d : ℝ | ⟪(0 : ℝ), d⟫_ℝ = 0} = Set.Iic (0 : ℝ) by ext d; simp,
    span_Iic_zero] using h

/-- Concrete SC-derivative witness on `Set.Iic (0 : ℝ)` at `(0, 0)`: `prodSubmoduleL2 ⊥ ⊤` belongs
to `scDerivative (Optimization.normalCone (Set.Iic 0)) 0 0`. -/
theorem prodSubmoduleL2_bot_top_mem_scDerivative_normalCone_Iic_zero :
    prodSubmoduleL2 (⊥ : Submodule ℝ ℝ) (⊤ : Submodule ℝ ℝ) ∈
      scDerivative (Optimization.normalCone (Set.Iic (0 : ℝ))) 0 0 := by
  have hv : (1 : ℝ) ∈ Optimization.polarCone {x : ℝ | ∀ _ : Fin 1, ⟪(1 : ℝ), x⟫_ℝ ≤ 0} :=
    Optimization.mem_polarCone_iff.mpr fun y hy ↦ by simpa using hy 0
  have h := prodSubmoduleL2_mem_scDerivative_normalCone_cone (fun _ : Fin 1 ↦ (1 : ℝ)) hv
  rw [← Iic_zero_eq_halfspace] at h
  simpa [Iic_zero_inter_orth_one] using h

/-- Negative SC-derivative witness on `Set.Iic (0 : ℝ)` at `(0, 0)`: `prodSubmoduleL2 ⊤ ⊤` does
not belong to `scDerivative (Optimization.normalCone (Set.Iic 0)) 0 0` since `finrank = 2 ≠ 1`. -/
theorem prodSubmoduleL2_top_top_notMem_scDerivative_normalCone_Iic_zero :
    prodSubmoduleL2 (⊤ : Submodule ℝ ℝ) (⊤ : Submodule ℝ ℝ) ∉
      scDerivative (Optimization.normalCone (Set.Iic (0 : ℝ))) 0 0 := by
  intro h; have hdim := h.1
  rw [finrank_prodSubmoduleL2, finrank_top, Module.finrank_self] at hdim; norm_num at hdim

/-- Concrete limiting-normal-cone witness on `Set.Iic (0 : ℝ)` at `(0, 0)`: `prodSubmoduleL2 ⊥ ⊤`
is contained in the primal limiting normal cone to `gph (Optimization.normalCone (Set.Iic 0))`. -/
theorem prodSubmoduleL2_bot_top_subset_innerLimitingNormalCone_normalCone_Iic_zero :
    (prodSubmoduleL2 (⊥ : Submodule ℝ ℝ) (⊤ : Submodule ℝ ℝ) : Set (WithLp 2 (ℝ × ℝ))) ⊆
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph (Optimization.normalCone (Set.Iic (0 : ℝ)))) 0 := by
  have h := prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone_cone
    (fun _ : Fin 1 ↦ (1 : ℝ)) (Optimization.zero_mem_polarCone _)
  rw [← Iic_zero_eq_halfspace] at h
  simpa [show Set.Iic (0 : ℝ) ∩ {d : ℝ | ⟪(0 : ℝ), d⟫_ℝ = 0} = Set.Iic (0 : ℝ) by ext d; simp,
    span_Iic_zero] using h

/-- Concrete limiting-normal-cone witness on `Set.Iic (0 : ℝ)` at `(0, 0)`: `prodSubmoduleL2 ⊤ ⊥`
is contained in the primal limiting normal cone to `gph (Optimization.normalCone (Set.Iic 0))`. -/
theorem prodSubmoduleL2_top_bot_subset_innerLimitingNormalCone_normalCone_Iic_zero :
    (prodSubmoduleL2 (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ) : Set (WithLp 2 (ℝ × ℝ))) ⊆
      innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph (Optimization.normalCone (Set.Iic (0 : ℝ)))) 0 := by
  have hv : (1 : ℝ) ∈ Optimization.polarCone {x : ℝ | ∀ _ : Fin 1, ⟪(1 : ℝ), x⟫_ℝ ≤ 0} :=
    Optimization.mem_polarCone_iff.mpr fun y hy ↦ by simpa using hy 0
  have h := prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone_cone
    (fun _ : Fin 1 ↦ (1 : ℝ)) hv
  rw [← Iic_zero_eq_halfspace] at h
  simpa [Iic_zero_inter_orth_one] using h

end ConcreteWitnesses

end VariationalAnalysis
