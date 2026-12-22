/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import TauCeti.Analysis.LocallyConvex.IsWeak
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.BanachAlaoglu
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Quasi-Completeness and Incompleteness of Weak-* Duals of Fréchet Spaces

This module develops the separation between quasi-completeness and completeness for locally convex
topological vector spaces via the weak-$*$ dual of infinite-dimensional Fréchet and barrelled
spaces:

1. **Separating duals of Hausdorff locally convex spaces**:
   `IsFrechetSpace.separatingDual` (using `TauCeti.instSeparatingDualOfLocallyConvexSpace`).
2. **Quasi-completeness of weak-$*$ duals**:
   `WeakDual.quasiCompleteSpace_of_barrelledSpace` and
   `WeakDual.quasiCompleteSpace_of_isFrechetSpace`, proved via the Banach–Steinhaus seminorm
   supremum and the general topological vector space Banach–Alaoglu compactness theorem.
3. **Algebraic dual completion identification**:
   `LinearMap.algebraicDualPairing`, `WeakDual.toAlgebraicWeakDual`,
   `WeakBilin.t2Space_algebraicDual`, `WeakBilin.completeSpace_algebraicDual`,
   `WeakDual.isEmbedding_toAlgebraicWeakDual`,
   `WeakDual.isUniformEmbedding_toAlgebraicWeakDual`,
   `WeakDual.denseRange_toAlgebraicWeakDual`,
   `WeakDual.algebraicDualAbstractCompletion`, and
   `WeakDual.completionUniformEquivAlgebraicWeakDual`, identifying the uniform completion of
   `(E', \sigma(E', E))` with the algebraic dual `(E^*, \sigma(E^*, E))` whenever `E` has a
   separating dual.
4. **Discontinuous linear functionals and weak-$*$ incompleteness**:
   `LinearMap.exists_not_continuous_of_infiniteDimensional`,
   `WeakDual.not_surjective_toAlgebraicWeakDual_of_infiniteDimensional`,
   `WeakDual.not_completeSpace_of_infiniteDimensional`, and
   `WeakDual.quasiComplete_and_not_complete_of_isFrechetSpace`.
5. **Concrete intended-domain separation witnesses**:
   `WeakDual.witness_lp_two_complex` on the Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$ and
   `WeakDual.witness_nat_pi_complex` on the non-normable Fréchet sequence space
   $\mathbb{C}^{\mathbb{N}}$, each exhibiting a nontrivial Hausdorff locally convex space that is
   quasi-complete yet not complete.

## Main declarations

- `IsFrechetSpace.separatingDual`
- `WeakDual.quasiCompleteSpace_of_barrelledSpace`,
  `WeakDual.quasiCompleteSpace_of_isFrechetSpace`
- `LinearMap.algebraicDualPairing`, `LinearMap.algebraicDualPairing_def`,
  `LinearMap.algebraicDualPairing_apply`, `LinearMap.algebraicDualPairing_injective`
- `WeakDual.toAlgebraicWeakDual`, `WeakDual.toAlgebraicWeakDual_def`,
  `WeakDual.toAlgebraicWeakDual_apply`, `WeakDual.toAlgebraicWeakDual_injective`
- `WeakBilin.t2Space_algebraicDual`, `WeakBilin.completeSpace_algebraicDual`
- `WeakDual.isEmbedding_toAlgebraicWeakDual`,
  `WeakDual.isUniformEmbedding_toAlgebraicWeakDual`,
  `WeakDual.denseRange_toAlgebraicWeakDual`,
  `WeakDual.algebraicDualAbstractCompletion`,
  `WeakDual.completionUniformEquivAlgebraicWeakDual`
- `LinearMap.exists_not_continuous_of_infiniteDimensional`,
  `WeakDual.not_surjective_toAlgebraicWeakDual_of_infiniteDimensional`,
  `WeakDual.not_completeSpace_of_infiniteDimensional`,
  `WeakDual.quasiComplete_and_not_complete_of_isFrechetSpace`
- `WeakDual.witness_lp_two_complex`, `WeakDual.witness_nat_pi_complex`

## Source correspondence

Formalizes the Section C.3.3 separation between quasi-completeness and completeness via the
weak-$*$ dual of infinite-dimensional Fréchet and barrelled spaces (following Bourbaki,
*Topological Vector Spaces*, Ch. III–IV, and Schaefer, *Topological Vector Spaces*, Ch. IV):

- Separating dual for Hausdorff locally convex and Fréchet spaces:
  `IsFrechetSpace.separatingDual`.
- Weak-$*$ quasi-completeness for barrelled and Fréchet spaces:
  `WeakDual.quasiCompleteSpace_of_barrelledSpace`,
  `WeakDual.quasiCompleteSpace_of_isFrechetSpace`.
- Completion of `(E', \sigma(E', E))` as the weak algebraic dual `(E^*, \sigma(E^*, E))`:
  `LinearMap.algebraicDualPairing`, `WeakDual.toAlgebraicWeakDual`,
  `WeakBilin.t2Space_algebraicDual`, `WeakBilin.completeSpace_algebraicDual`,
  `WeakDual.isUniformEmbedding_toAlgebraicWeakDual`,
  `WeakDual.denseRange_toAlgebraicWeakDual`,
  `WeakDual.algebraicDualAbstractCompletion`,
  `WeakDual.completionUniformEquivAlgebraicWeakDual`.
- Existence of discontinuous linear functionals on infinite-dimensional first-countable
  topological vector spaces and weak-$*$ incompleteness:
  `LinearMap.exists_not_continuous_of_infiniteDimensional`,
  `WeakDual.not_surjective_toAlgebraicWeakDual_of_infiniteDimensional`,
  `WeakDual.not_completeSpace_of_infiniteDimensional`,
  `WeakDual.quasiComplete_and_not_complete_of_isFrechetSpace`.
- Concrete separation witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$ and $\mathbb{C}^{\mathbb{N}}$:
  `WeakDual.witness_lp_two_complex`, `WeakDual.witness_nat_pi_complex`.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder

/-! ### Separating duals of Hausdorff locally convex and Fréchet spaces -/

section SeparatingDualHelpers

/-- Every Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ has a separating
continuous dual. -/
theorem IsFrechetSpace.separatingDual {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [h : IsFrechetSpace 𝕜 E] :
    SeparatingDual 𝕜 E := by
  have _ : IsUniformAddGroup E := h.isUniformAddGroup
  have _ : T2Space E := h.t2Space
  have _ : LocallyConvexSpace ℝ E := h.locallyConvexSpace
  exact TauCeti.instSeparatingDualOfLocallyConvexSpace

end SeparatingDualHelpers

/-! ### Quasi-completeness of the weak-$*$ dual of barrelled and Fréchet spaces -/

section WeakDualQuasiComplete

/-- The weak-$*$ dual of a barrelled topological vector space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, endowed with its canonical topological-group
uniformity `IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)`, is quasi-complete. -/
theorem WeakDual.quasiCompleteSpace_of_barrelledSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] :
    @QuasiCompleteSpace 𝕜 (WeakDual 𝕜 E) _
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) _ _ := by
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  refine ⟨fun S hSb hSc ↦ ?_⟩
  have hpt : ∀ x : E, BddAbove ((fun φ : WeakDual 𝕜 E ↦ ‖φ x‖) '' S) :=
    (LinearMap.IsWeak.isVonNBounded_iff (WeakDual.pairing 𝕜 E)).mp hSb
  let p : S → Seminorm 𝕜 E := fun φ ↦ LinearMap.toSeminorm φ.val.toStrongDual.toLinearMap
  have hp_bdd : BddAbove (range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    obtain ⟨M, hM⟩ := hpt x
    refine ⟨M, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact hM ⟨φ.val, φ.property, rfl⟩
  have hp_cont : Continuous (⨆ φ : S, p φ : Seminorm 𝕜 E) := by
    have h := Seminorm.continuous_iSup p
      (fun φ ↦ continuous_norm.comp φ.val.toStrongDual.continuous) hp_bdd
    rwa [Seminorm.coe_iSup_eq hp_bdd]
  have hU : (⨆ φ : S, p φ).ball 0 1 ∈ 𝓝 (0 : E) := Seminorm.ball_mem_nhds hp_cont one_pos
  have hS_sub : S ⊆ WeakDual.polar 𝕜 ((⨆ φ : S, p φ).ball 0 1) := by
    intro φ hφ x hx
    rw [Seminorm.mem_ball_zero] at hx
    have hle : p ⟨φ, hφ⟩ x ≤ (⨆ ψ : S, p ψ) x := by
      rw [Seminorm.coe_iSup_eq hp_bdd, iSup_apply]
      exact le_ciSup (Seminorm.bddAbove_range_iff.mp hp_bdd x) ⟨φ, hφ⟩
    exact hle.trans hx.le
  exact ((WeakDual.isCompact_polar_of_mem_nhds hU).of_isClosed_subset hSc hS_sub).isComplete

/-- The weak-$*$ dual of a Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
endowed with its canonical topological-group uniformity
`IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)`, is quasi-complete. -/
theorem WeakDual.quasiCompleteSpace_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [h : IsFrechetSpace 𝕜 E] :
    @QuasiCompleteSpace 𝕜 (WeakDual 𝕜 E) _
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) _ _ := by
  have _ : IsUniformAddGroup E := h.isUniformAddGroup
  have _ : BarrelledSpace 𝕜 E := h.barrelledSpace
  exact WeakDual.quasiCompleteSpace_of_barrelledSpace

end WeakDualQuasiComplete

/-! ### Algebraic dual pairing and uniform completion of the weak-$*$ dual -/

section AlgebraicDualCompletion

section AlgebraicDualPairing

variable (𝕜 E : Type*) [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- The canonical evaluation bilinear pairing between the algebraic dual `E →ₗ[𝕜] 𝕜` and `E`,
mapping `(φ, x)` to `φ x`. -/
def LinearMap.algebraicDualPairing : (E →ₗ[𝕜] 𝕜) →ₗ[𝕜] E →ₗ[𝕜] 𝕜 :=
  (LinearMap.applyₗ (R := 𝕜) (M := E) (M₂ := 𝕜)).flip

/-- Definitional unfolding of `LinearMap.algebraicDualPairing`. -/
theorem LinearMap.algebraicDualPairing_def :
    LinearMap.algebraicDualPairing 𝕜 E =
      (LinearMap.applyₗ (R := 𝕜) (M := E) (M₂ := 𝕜)).flip := rfl

@[simp, grind =]
theorem LinearMap.algebraicDualPairing_apply (φ : E →ₗ[𝕜] 𝕜) (x : E) :
    LinearMap.algebraicDualPairing 𝕜 E φ x = φ x := rfl

/-- The canonical algebraic dual pairing is injective in its first argument. -/
theorem LinearMap.algebraicDualPairing_injective :
    Injective (LinearMap.algebraicDualPairing 𝕜 E) :=
  fun _ _ h ↦ LinearMap.ext fun x ↦ congr_arg (fun f : E →ₗ[𝕜] 𝕜 ↦ f x) h

end AlgebraicDualPairing

section ToAlgebraicWeakDual

variable (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- The canonical inclusion `WeakDual 𝕜 E →ₗ[𝕜] WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)`
forgetting continuity of a linear functional. -/
noncomputable def WeakDual.toAlgebraicWeakDual :
    WeakDual 𝕜 E →ₗ[𝕜] WeakBilin (LinearMap.algebraicDualPairing 𝕜 E) where
  toFun φ := φ.toStrongDual.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `WeakDual.toAlgebraicWeakDual`. -/
theorem WeakDual.toAlgebraicWeakDual_def (φ : WeakDual 𝕜 E) :
    WeakDual.toAlgebraicWeakDual 𝕜 E φ = φ.toStrongDual.toLinearMap := rfl

@[simp, grind =]
theorem WeakDual.toAlgebraicWeakDual_apply (φ : WeakDual 𝕜 E) (x : E) :
    LinearMap.algebraicDualPairing 𝕜 E (WeakDual.toAlgebraicWeakDual 𝕜 E φ) x = φ x := rfl

/-- The canonical map from `WeakDual 𝕜 E` to the weak algebraic dual is injective. -/
theorem WeakDual.toAlgebraicWeakDual_injective :
    Injective (WeakDual.toAlgebraicWeakDual 𝕜 E) := by
  intro φ ψ h
  exact DFunLike.ext _ _ fun x ↦ congr_arg (fun f : E →ₗ[𝕜] 𝕜 ↦ f x) h

/-- The canonical inclusion of `WeakDual 𝕜 E` into the weak algebraic dual
`WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)` is a topological embedding. -/
theorem WeakDual.isEmbedding_toAlgebraicWeakDual :
    IsEmbedding (WeakDual.toAlgebraicWeakDual 𝕜 E) := by
  have hW : IsEmbedding (fun (φ : WeakDual 𝕜 E) (x : E) ↦ φ x) :=
    LinearMap.IsWeak.isEmbedding (B := WeakDual.pairing 𝕜 E)
      (fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ LinearMap.congr_fun h x)
  have hA : IsEmbedding
      (fun (ψ : WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) (x : E) ↦
        LinearMap.algebraicDualPairing 𝕜 E ψ x) :=
    LinearMap.IsWeak.isEmbedding (B := WeakBilin.pairing (LinearMap.algebraicDualPairing 𝕜 E))
      (WeakBilin.pairing_injective (LinearMap.algebraicDualPairing_injective 𝕜 E))
  exact (hA.of_comp_iff).mp hW

end ToAlgebraicWeakDual

/-- The weak algebraic dual `WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)` is Hausdorff whenever
the scalar semiring `𝕜` is Hausdorff. -/
theorem WeakBilin.t2Space_algebraicDual (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] [AddCommMonoid E] [Module 𝕜 E] :
    T2Space (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
  (LinearMap.IsWeak.isEmbedding (B := WeakBilin.pairing (LinearMap.algebraicDualPairing 𝕜 E))
    (WeakBilin.pairing_injective (LinearMap.algebraicDualPairing_injective 𝕜 E))).t2Space

/-- The weak algebraic dual `WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)` over a complete
Hausdorff uniform commutative ring `𝕜` is complete with respect to its canonical topological-group
uniformity `IsTopologicalAddGroup.rightUniformSpace`. -/
theorem WeakBilin.completeSpace_algebraicDual (𝕜 E : Type*) [CommRing 𝕜] [UniformSpace 𝕜]
    [IsUniformAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [T2Space 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] :
    @CompleteSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))
      (IsTopologicalAddGroup.rightUniformSpace
        (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))) := by
  let B := LinearMap.algebraicDualPairing 𝕜 E
  let _ : UniformSpace (WeakBilin B) := IsTopologicalAddGroup.rightUniformSpace (WeakBilin B)
  have _ : IsUniformAddGroup (WeakBilin B) := isUniformAddGroup_of_addCommGroup
  let ι : WeakBilin B →+ (E → 𝕜) :=
    { toFun := fun φ x ↦ B φ x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hι_emb : IsEmbedding ι :=
    LinearMap.IsWeak.isEmbedding (B := WeakBilin.pairing B)
      (WeakBilin.pairing_injective (LinearMap.algebraicDualPairing_injective 𝕜 E))
  have hι_uemb : IsUniformEmbedding ι := AddMonoidHom.isUniformEmbedding_of_isEmbedding hι_emb
  rw [completeSpace_iff_isComplete_range hι_uemb.isUniformInducing]
  have hrange : range ι = range ((↑) : (E →ₗ[𝕜] 𝕜) → E → 𝕜) := rfl
  rw [hrange]
  exact (LinearMap.isClosed_range_coe E 𝕜 (.id 𝕜)).isComplete

/-- The canonical inclusion `WeakDual.toAlgebraicWeakDual 𝕜 E` is a uniform embedding with respect
to `IsTopologicalAddGroup.rightUniformSpace` on both domain and codomain. -/
theorem WeakDual.isUniformEmbedding_toAlgebraicWeakDual (𝕜 E : Type*) [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    @IsUniformEmbedding (WeakDual 𝕜 E) (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E))
      (IsTopologicalAddGroup.rightUniformSpace
        (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)))
      (WeakDual.toAlgebraicWeakDual 𝕜 E) := by
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  let _ : UniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
    IsTopologicalAddGroup.rightUniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))
  have _ : IsUniformAddGroup (WeakDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
  have _ : IsUniformAddGroup (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
    isUniformAddGroup_of_addCommGroup
  exact AddMonoidHom.isUniformEmbedding_of_isEmbedding
    (f := (WeakDual.toAlgebraicWeakDual 𝕜 E).toAddMonoidHom)
    (WeakDual.isEmbedding_toAlgebraicWeakDual 𝕜 E)

/-- When `E` has a separating continuous dual over a topological field `𝕜`, the image of
`WeakDual 𝕜 E` is dense in the weak algebraic dual
`WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)`. -/
theorem WeakDual.denseRange_toAlgebraicWeakDual (𝕜 E : Type*) [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [SeparatingDual 𝕜 E] :
    DenseRange (WeakDual.toAlgebraicWeakDual 𝕜 E) := by
  intro φ
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hIfin, t, ht, htV⟩ := hV
  let W : Submodule 𝕜 E := Submodule.span 𝕜 I
  have _ : FiniteDimensional 𝕜 W := Module.Finite.span_of_finite 𝕜 hIfin
  have hsurj : Surjective (W.subtype.dualMap ∘ ContinuousLinearMap.toLinearMap) :=
    SeparatingDual.dualMap_surjective_iff.mpr W.injective_subtype
  let φ' : E →ₗ[𝕜] 𝕜 := LinearMap.algebraicDualPairing 𝕜 E φ
  obtain ⟨ψ, hψ⟩ := hsurj (φ'.comp W.subtype)
  refine ⟨WeakDual.toAlgebraicWeakDual 𝕜 E (StrongDual.toWeakDual ψ), hVU (htV ?_),
    mem_range_self _⟩
  intro x hx
  have hval : ψ x = φ' x := by
    have hxW : x ∈ W := Submodule.subset_span hx
    simpa only [Function.comp_apply, LinearMap.dualMap_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, ContinuousLinearMap.coe_coe] using
      LinearMap.congr_fun hψ ⟨x, hxW⟩
  change LinearMap.algebraicDualPairing 𝕜 E (WeakDual.toAlgebraicWeakDual 𝕜 E
    (StrongDual.toWeakDual ψ)) x ∈ t x
  simpa only [WeakDual.toAlgebraicWeakDual_apply, StrongDual.toWeakDual_apply, hval] using
    (mem_of_mem_nhds (ht x) : LinearMap.algebraicDualPairing 𝕜 E φ x ∈ t x)

section CompletionPackage

variable (𝕜 E : Type*) [Field 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜] [IsTopologicalRing 𝕜]
  [T2Space 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [SeparatingDual 𝕜 E]

/-- The weak algebraic dual `WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)`, equipped with its
canonical topological-group uniformity, forms an `AbstractCompletion` of `WeakDual 𝕜 E` whenever
`E` has a separating continuous dual. -/
noncomputable def WeakDual.algebraicDualAbstractCompletion :
    @AbstractCompletion (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) :=
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  let _ : UniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
    IsTopologicalAddGroup.rightUniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))
  have _ : T2Space (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
    WeakBilin.t2Space_algebraicDual 𝕜 E
  { space := WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)
    coe := WeakDual.toAlgebraicWeakDual 𝕜 E
    uniformStruct :=
      IsTopologicalAddGroup.rightUniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))
    complete := WeakBilin.completeSpace_algebraicDual 𝕜 E
    separation := inferInstance
    isUniformInducing := (WeakDual.isUniformEmbedding_toAlgebraicWeakDual 𝕜 E).isUniformInducing
    dense := WeakDual.denseRange_toAlgebraicWeakDual 𝕜 E }

/-- The underlying space of `WeakDual.algebraicDualAbstractCompletion 𝕜 E` is the weak algebraic
dual `WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)`. -/
@[simp, grind =]
theorem WeakDual.algebraicDualAbstractCompletion_space :
    @AbstractCompletion.space (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E))
      (WeakDual.algebraicDualAbstractCompletion 𝕜 E) =
      WeakBilin (LinearMap.algebraicDualPairing 𝕜 E) := rfl

/-- The canonical map of `WeakDual.algebraicDualAbstractCompletion 𝕜 E` is
`WeakDual.toAlgebraicWeakDual 𝕜 E`. -/
@[simp, grind =]
theorem WeakDual.algebraicDualAbstractCompletion_coe (φ : WeakDual 𝕜 E) :
    @AbstractCompletion.coe (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E))
      (WeakDual.algebraicDualAbstractCompletion 𝕜 E) φ =
      WeakDual.toAlgebraicWeakDual 𝕜 E φ := rfl

/-- The canonical uniform equivalence identifying the separated uniform completion of
`WeakDual 𝕜 E` (under `IsTopologicalAddGroup.rightUniformSpace`) with the weak algebraic dual
`WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)`. -/
noncomputable def WeakDual.completionUniformEquivAlgebraicWeakDual :
    let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
    let _ : UniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
      IsTopologicalAddGroup.rightUniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))
    UniformSpace.Completion (WeakDual 𝕜 E) ≃ᵤ
      WeakBilin (LinearMap.algebraicDualPairing 𝕜 E) :=
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  AbstractCompletion.compareEquiv UniformSpace.Completion.cPkg
    (WeakDual.algebraicDualAbstractCompletion 𝕜 E)

/-- The completion equivalence `WeakDual.completionUniformEquivAlgebraicWeakDual` extends
`WeakDual.toAlgebraicWeakDual` on the canonical image of `WeakDual 𝕜 E`. -/
@[simp, grind =]
theorem WeakDual.completionUniformEquivAlgebraicWeakDual_coe (φ : WeakDual 𝕜 E) :
    (WeakDual.completionUniformEquivAlgebraicWeakDual 𝕜 E)
      (@UniformSpace.Completion.coe' (WeakDual 𝕜 E)
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) φ) =
      WeakDual.toAlgebraicWeakDual 𝕜 E φ := by
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  exact AbstractCompletion.compare_coe UniformSpace.Completion.cPkg
    (WeakDual.algebraicDualAbstractCompletion 𝕜 E) φ

/-- The inverse of `WeakDual.completionUniformEquivAlgebraicWeakDual` maps the image of `φ` in the
weak algebraic dual back to the canonical image of `φ` in the uniform completion. -/
@[simp, grind =]
theorem WeakDual.completionUniformEquivAlgebraicWeakDual_symm_toAlgebraicWeakDual
    (φ : WeakDual 𝕜 E) :
    (@UniformEquiv.symm _ _ _
      (IsTopologicalAddGroup.rightUniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)))
      (WeakDual.completionUniformEquivAlgebraicWeakDual 𝕜 E))
      (WeakDual.toAlgebraicWeakDual 𝕜 E φ) =
      @UniformSpace.Completion.coe' (WeakDual 𝕜 E)
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) φ := by
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  exact AbstractCompletion.compare_coe (WeakDual.algebraicDualAbstractCompletion 𝕜 E)
    UniformSpace.Completion.cPkg φ

end CompletionPackage

end AlgebraicDualCompletion

/-! ### Discontinuous linear functionals and weak-$*$ incompleteness -/

section DiscontinuousAndIncomplete

/-- Every infinite-dimensional first-countable topological vector space over a nontrivially normed
field admits a discontinuous linear functional. -/
theorem LinearMap.exists_not_continuous_of_infiniteDimensional {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [FirstCountableTopology E] (hinf : ¬ Module.Finite 𝕜 E) :
    ∃ φ : E →ₗ[𝕜] 𝕜, ¬ Continuous φ := by
  classical
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (0 : E))
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have hI_inf : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 E) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hinf (Module.Finite.of_basis b)
  let e : ℕ ↪ Module.Basis.ofVectorSpaceIndex 𝕜 E := Infinite.natEmbedding _
  have hchoose : ∀ n : ℕ, ∃ c : 𝕜, c ≠ 0 ∧ c • b (e n) ∈ U n := by
    intro n
    have hcont : Continuous fun c : 𝕜 ↦ c • b (e n) := continuous_id.smul continuous_const
    have hpre : (fun c : 𝕜 ↦ c • b (e n)) ⁻¹' U n ∈ 𝓝 (0 : 𝕜) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa only [zero_smul] using hU.mem n)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hpre
    obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt 𝕜 hδ_pos
    refine ⟨c, norm_pos_iff.mp hc_pos, hδ ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right] using hc_lt
  choose c hc_ne hc_mem using hchoose
  let φ : E →ₗ[𝕜] 𝕜 :=
    b.constr 𝕜 fun i ↦ if h : ∃ n : ℕ, e n = i then (c h.choose)⁻¹ else 0
  refine ⟨φ, fun hφ_cont ↦ ?_⟩
  have hball : φ ⁻¹' Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (0 : E) :=
    hφ_cont.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using Metric.ball_mem_nhds (0 : 𝕜) one_pos)
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hball
  have hmem : φ (c n • b (e n)) ∈ Metric.ball (0 : 𝕜) 1 := hn (hc_mem n)
  have hval : φ (c n • b (e n)) = 1 := by
    have hex : ∃ m : ℕ, e m = e n := ⟨n, rfl⟩
    have hch : hex.choose = n := e.injective hex.choose_spec
    rw [map_smul, smul_eq_mul]
    simp only [φ, Module.Basis.constr_basis, dite_eq_left hex, hch, mul_inv_cancel₀ (hc_ne n)]
  rw [hval, Metric.mem_ball, dist_zero_right, norm_one] at hmem
  exact lt_irrefl 1 hmem

/-- On an infinite-dimensional first-countable topological vector space over a nontrivially normed
field, the inclusion of `WeakDual 𝕜 E` into the weak algebraic dual is not surjective. -/
theorem WeakDual.not_surjective_toAlgebraicWeakDual_of_infiniteDimensional {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [FirstCountableTopology E] (hinf : ¬ Module.Finite 𝕜 E) :
    ¬ Surjective (WeakDual.toAlgebraicWeakDual 𝕜 E) := by
  intro hsurj
  obtain ⟨φ, hφ⟩ := LinearMap.exists_not_continuous_of_infiniteDimensional (𝕜 := 𝕜) (E := E) hinf
  obtain ⟨ψ, hψ⟩ := hsurj φ
  have hfun : (φ : E → 𝕜) = (ψ : E → 𝕜) := by
    funext x
    exact (congr_arg (fun f : E →ₗ[𝕜] 𝕜 ↦ f x) hψ).symm
  exact hφ (hfun ▸ ψ.continuous)

/-- On an infinite-dimensional first-countable topological vector space with separating dual over a
nontrivially normed field, `WeakDual 𝕜 E` is not complete with respect to its canonical
topological-group uniformity `IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)`. -/
theorem WeakDual.not_completeSpace_of_infiniteDimensional {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [FirstCountableTopology E]
    [SeparatingDual 𝕜 E] (hinf : ¬ Module.Finite 𝕜 E) :
    ¬ @CompleteSpace (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) := by
  intro hcomp
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  let _ : UniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
    IsTopologicalAddGroup.rightUniformSpace (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E))
  have _ : T2Space (WeakBilin (LinearMap.algebraicDualPairing 𝕜 E)) :=
    WeakBilin.t2Space_algebraicDual 𝕜 E
  have huemb : IsUniformEmbedding (WeakDual.toAlgebraicWeakDual 𝕜 E) :=
    WeakDual.isUniformEmbedding_toAlgebraicWeakDual 𝕜 E
  have hrange_complete : IsComplete (range (WeakDual.toAlgebraicWeakDual 𝕜 E)) :=
    (completeSpace_iff_isComplete_range huemb.isUniformInducing).mp hcomp
  have hrange_univ : range (WeakDual.toAlgebraicWeakDual 𝕜 E) = univ :=
    hrange_complete.isClosed.closure_eq.symm.trans
      (WeakDual.denseRange_toAlgebraicWeakDual 𝕜 E).closure_range
  exact WeakDual.not_surjective_toAlgebraicWeakDual_of_infiniteDimensional hinf
    (range_eq_univ.mp hrange_univ)

/-- The weak-$*$ dual of any infinite-dimensional Fréchet space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is a Hausdorff, locally convex, quasi-complete
topological vector space that is not complete (with respect to
`IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)`). -/
theorem WeakDual.quasiComplete_and_not_complete_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E]
    [h : IsFrechetSpace 𝕜 E] (hinf : ¬ Module.Finite 𝕜 E) :
    T2Space (WeakDual 𝕜 E) ∧
      LocallyConvexSpace 𝕜 (WeakDual 𝕜 E) ∧
      @QuasiCompleteSpace 𝕜 (WeakDual 𝕜 E) _
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) _ _ ∧
      ¬ @CompleteSpace (WeakDual 𝕜 E)
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)) := by
  have _ : IsUniformAddGroup E := h.isUniformAddGroup
  have _ : FirstCountableTopology E := h.firstCountableTopology
  have _ : SeparatingDual 𝕜 E := h.separatingDual
  exact ⟨inferInstance, TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance,
    WeakDual.quasiCompleteSpace_of_isFrechetSpace,
    WeakDual.not_completeSpace_of_infiniteDimensional hinf⟩

end DiscontinuousAndIncomplete

/-! ### Concrete intended-domain separation witnesses -/

section SeparationWitnesses

/-- Concrete Banach-space witness: the weak-$*$ dual of $\ell^2(\mathbb{N}; \mathbb{C})$ is a
nontrivial, Hausdorff, locally convex, quasi-complete space that is not complete under its
canonical topological-group uniformity. -/
theorem WeakDual.witness_lp_two_complex :
    Nontrivial (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      T2Space (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      LocallyConvexSpace ℂ (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      @QuasiCompleteSpace ℂ (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) _
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) _ _ ∧
      ¬ @CompleteSpace (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) := by
  have _ : IsFrechetSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := IsFrechetSpace.of_normed
  have hinf : ¬ Module.Finite ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite
  have hnontriv : Nontrivial (WeakDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    refine ⟨StrongDual.toWeakDual (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0), 0, fun h ↦ ?_⟩
    have h0 := DFunLike.congr_fun h (lp.single 2 0 (1 : ℂ))
    simp only [StrongDual.toWeakDual_apply, lp.evalCLM_apply, lp.single_apply_self] at h0
    exact one_ne_zero h0
  exact ⟨hnontriv, WeakDual.quasiComplete_and_not_complete_of_isFrechetSpace hinf⟩

/-- Concrete non-normable Fréchet-space witness: the weak-$*$ dual of the sequence space
$\mathbb{C}^{\mathbb{N}}$ is a nontrivial, Hausdorff, locally convex, quasi-complete space that is
not complete under its canonical topological-group uniformity. -/
theorem WeakDual.witness_nat_pi_complex :
    Nontrivial (WeakDual ℂ (ℕ → ℂ)) ∧
      T2Space (WeakDual ℂ (ℕ → ℂ)) ∧
      LocallyConvexSpace ℂ (WeakDual ℂ (ℕ → ℂ)) ∧
      @QuasiCompleteSpace ℂ (WeakDual ℂ (ℕ → ℂ)) _
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℂ (ℕ → ℂ))) _ _ ∧
      ¬ @CompleteSpace (WeakDual ℂ (ℕ → ℂ))
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℂ (ℕ → ℂ))) := by
  have _ : IsFrechetSpace ℂ (ℕ → ℂ) :=
    @IsFrechetSpace.pi ℂ ℕ _ _ (fun _ ↦ ℂ) _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)
  have hinf : ¬ Module.Finite ℂ (ℕ → ℂ) := fun _ ↦
    Infinite.not_finite (Pi.linearIndependent_single_one ℕ ℂ).finite
  have hnontriv : Nontrivial (WeakDual ℂ (ℕ → ℂ)) := by
    refine ⟨StrongDual.toWeakDual (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ ℂ) 0),
      0, fun h ↦ ?_⟩
    have h0 := DFunLike.congr_fun h (fun _ : ℕ ↦ (1 : ℂ))
    simp only [StrongDual.toWeakDual_apply, ContinuousLinearMap.proj_apply] at h0
    exact one_ne_zero h0
  exact ⟨hnontriv, WeakDual.quasiComplete_and_not_complete_of_isFrechetSpace hinf⟩

end SeparationWitnesses
