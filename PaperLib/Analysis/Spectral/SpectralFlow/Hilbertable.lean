/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Fredholm.SelfAdjoint
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Hilbertable Spaces, Fredholm Bilinear Forms, and the Codimension Grassmannian

This file develops diamond-free infrastructure for Hilbertable topological vector spaces,
continuous bilinear forms of Fredholm type over real Hilbertable Banach spaces, and the
finite-codimensional Grassmannian equipped with its canonical Banach graph-chart topology.

## Main declarations

* `SpectralFlow.IsHilbertable`, `SpectralFlow.HilbertableModel`,
  `SpectralFlow.IsHilbertable.modelEquiv`: Hilbertable topological vector spaces and their
  diamond-free Hilbert model equivalence.
* `SpectralFlow.IsHilbertable.of_continuousLinearEquiv`,
  `SpectralFlow.instIsHilbertableSubmodule`, `SpectralFlow.instIsHilbertableQuotient`,
  `SpectralFlow.instIsHilbertableProd`: stability of Hilbertable spaces.
* `ContinuousLinearMap.restrictBilin`, `ContinuousLinearMap.congrBilin`,
  `ContinuousLinearMap.rieszOp`, `ContinuousLinearMap.bilinOfOp`: restriction, congruence, and
  Riesz operator representation for continuous bilinear forms.
* `ContinuousLinearMap.IsFredholm.restrictBilin`,
  `ContinuousLinearMap.IsFredholm.finiteDimensional_orthogonal`,
  `ContinuousLinearMap.IsFredholm.isInvertible_of_ker_eq_bot`,
  `ContinuousLinearMap.IsFredholm.isTopCompl_orthogonal_of_disjoint`: Fredholm and splitting theory
  for symmetric and skew-symmetric bilinear forms on Hilbertable spaces.
* `SpectralFlow.CodimGrassmannian`, `SpectralFlow.DimGrassmannian`,
  `SpectralFlow.CodimGrassmannian.graphChart`, `SpectralFlow.CodimGrassmannian.mapHomeomorph`,
  `SpectralFlow.CodimGrassmannian.isEmbedding_starProjection`,
  `SpectralFlow.CodimGrassmannian.orthogonalHomeomorph`: finite-codimensional Grassmannian, graph
  charts, and duality with the finite-dimensional Grassmannian.

## References

* Henrique Vitório, *The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in
  a Symplectic Reduction*, arXiv:2410.06930 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module Submodule Topology
open scoped InnerProductSpace

universe u v

/-! ### Hilbertable topological vector spaces -/

namespace SpectralFlow

section Hilbertable

/-- A topological vector space `E` over `𝕜` (`RCLike 𝕜`) is *Hilbertable* if `E` admits a complete
inner product space structure inducing its addition, scalar multiplication, and topology. -/
class IsHilbertable (𝕜 : Type*) [RCLike 𝕜] (E : Type u)
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Prop where
  /-- Existence of a complete inner product space structure compatible with `E`. -/
  exists_innerProductSpace :
    ∃ (ng : NormedAddCommGroup E), ng.toAddCommGroup = ‹AddCommGroup E› ∧
      ng.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace E› ∧
      ∃ (ip : @InnerProductSpace 𝕜 E _ ng.toSeminormedAddCommGroup),
        (∀ (c : 𝕜) (x : E), @HSMul.hSMul 𝕜 E E (@instHSMul 𝕜 E ip.toSMul) c x = c • x) ∧
        @CompleteSpace E ng.toUniformSpace

/-- Definitional unfolding of `IsHilbertable`. -/
theorem isHilbertable_def (𝕜 : Type*) [RCLike 𝕜] (E : Type u)
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    IsHilbertable 𝕜 E ↔ ∃ (ng : NormedAddCommGroup E), ng.toAddCommGroup = ‹AddCommGroup E› ∧
      ng.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace E› ∧
      ∃ (ip : @InnerProductSpace 𝕜 E _ ng.toSeminormedAddCommGroup),
        (∀ (c : 𝕜) (x : E), @HSMul.hSMul 𝕜 E E (@instHSMul 𝕜 E ip.toSMul) c x = c • x) ∧
        @CompleteSpace E ng.toUniformSpace :=
  ⟨fun h ↦ h.exists_innerProductSpace, fun h ↦ ⟨h⟩⟩

/-- Every complete inner product space is Hilbertable. -/
instance instIsHilbertableOfInnerProductSpace {𝕜 : Type*} [RCLike 𝕜] {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] : IsHilbertable 𝕜 H :=
  ⟨⟨‹NormedAddCommGroup H›, rfl, rfl, ‹InnerProductSpace 𝕜 H›, fun _ _ ↦ rfl, ‹CompleteSpace H›⟩⟩

/-- Type tag equipping a Hilbertable topological vector space `E` with a chosen compatible complete
inner product space structure extracted from `[IsHilbertable 𝕜 E]`, avoiding typeclass diamonds. -/
@[expose, nolint unusedArguments] def HilbertableModel (_𝕜 : Type*) (E : Type u) : Type u := E

namespace HilbertableModel
variable {𝕜 : Type*} {E : Type u}

/-- Wraps an element of `E` into `HilbertableModel 𝕜 E`. -/
@[expose] def ofVal (x : E) : HilbertableModel 𝕜 E := x

/-- Extracts the underlying element of `E` from `HilbertableModel 𝕜 E`. -/
@[expose] def val (x : HilbertableModel 𝕜 E) : E := x

/-- Extensionality for `HilbertableModel`. -/
@[ext] theorem ext {x y : HilbertableModel 𝕜 E} (h : x.val = y.val) : x = y := h

@[simp, grind =] theorem val_ofVal (x : E) : (ofVal x : HilbertableModel 𝕜 E).val = x := rfl

@[simp, grind =] theorem ofVal_val (x : HilbertableModel 𝕜 E) : ofVal x.val = x := rfl

section Instances
variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsHilbertable 𝕜 E]

/-- Chosen compatible `NormedAddCommGroup` structure on `HilbertableModel 𝕜 E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertableModel 𝕜 E) :=
  Classical.choose (IsHilbertable.exists_innerProductSpace (𝕜 := 𝕜) (E := E))

private theorem toAddCommGroup_eq :
    (instNormedAddCommGroup (𝕜 := 𝕜) (E := E)).toAddCommGroup = ‹AddCommGroup E› :=
  (Classical.choose_spec (IsHilbertable.exists_innerProductSpace (𝕜 := 𝕜) (E := E))).1

private theorem toTopologicalSpace_eq :
    (instNormedAddCommGroup (𝕜 := 𝕜) (E := E)).toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace E› :=
  (Classical.choose_spec (IsHilbertable.exists_innerProductSpace (𝕜 := 𝕜) (E := E))).2.1

/-- Chosen compatible `InnerProductSpace 𝕜` structure on `HilbertableModel 𝕜 E`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace 𝕜 (HilbertableModel 𝕜 E) :=
  Classical.choose
    (Classical.choose_spec (IsHilbertable.exists_innerProductSpace (𝕜 := 𝕜) (E := E))).2.2

private theorem smul_eq (c : 𝕜) (x : E) : (c • (ofVal x : HilbertableModel 𝕜 E)).val = c • x :=
  (Classical.choose_spec
    (Classical.choose_spec (IsHilbertable.exists_innerProductSpace (𝕜 := 𝕜) (E := E))).2.2).1 c x

/-- Completeness of `HilbertableModel 𝕜 E`. -/
instance instCompleteSpace : CompleteSpace (HilbertableModel 𝕜 E) :=
  (Classical.choose_spec
    (Classical.choose_spec (IsHilbertable.exists_innerProductSpace (𝕜 := 𝕜) (E := E))).2.2).2

@[simp] theorem ofVal_add (x y : E) :
    (ofVal (x + y) : HilbertableModel 𝕜 E) = ofVal x + ofVal y := by
  change @Add.add E ‹AddCommGroup E›.toAdd x y =
    @Add.add E (instNormedAddCommGroup (𝕜 := 𝕜) (E := E)).toAddCommGroup.toAdd x y
  rw [toAddCommGroup_eq]

@[simp] theorem val_add (x y : HilbertableModel 𝕜 E) : (x + y).val = x.val + y.val :=
  (congrArg val (ofVal_add (𝕜 := 𝕜) x.val y.val)).symm

@[simp] theorem ofVal_zero : (ofVal (0 : E) : HilbertableModel 𝕜 E) = 0 := by
  change @Zero.zero E ‹AddCommGroup E›.toZero =
    @Zero.zero E (instNormedAddCommGroup (𝕜 := 𝕜) (E := E)).toAddCommGroup.toZero
  rw [toAddCommGroup_eq]

@[simp] theorem val_zero : (0 : HilbertableModel 𝕜 E).val = 0 :=
  (congrArg val (ofVal_zero (𝕜 := 𝕜) (E := E))).symm

@[simp] theorem ofVal_smul (c : 𝕜) (x : E) :
    (ofVal (c • x) : HilbertableModel 𝕜 E) = c • ofVal x := HilbertableModel.ext (smul_eq c x).symm

@[simp] theorem val_smul (c : 𝕜) (x : HilbertableModel 𝕜 E) : (c • x).val = c • x.val :=
  smul_eq c x.val

end Instances
end HilbertableModel

namespace IsHilbertable

/-- Canonical continuous `𝕜`-linear equivalence from `E` onto `HilbertableModel 𝕜 E`. -/
@[expose] def modelEquiv (𝕜 : Type*) (E : Type u) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsHilbertable 𝕜 E] : E ≃L[𝕜] HilbertableModel 𝕜 E where
  toFun := HilbertableModel.ofVal
  invFun := HilbertableModel.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := HilbertableModel.ofVal_add
  map_smul' := HilbertableModel.ofVal_smul
  continuous_toFun := continuous_iff_le_induced.mpr <| by
    let ng := HilbertableModel.instNormedAddCommGroup (𝕜 := 𝕜) (E := E)
    change ‹TopologicalSpace E› ≤ TopologicalSpace.induced id ng.toUniformSpace.toTopologicalSpace
    rw [induced_id]; exact HilbertableModel.toTopologicalSpace_eq.symm.le
  continuous_invFun := continuous_iff_le_induced.mpr <| by
    let ng := HilbertableModel.instNormedAddCommGroup (𝕜 := 𝕜) (E := E)
    change ng.toUniformSpace.toTopologicalSpace ≤ TopologicalSpace.induced id ‹TopologicalSpace E›
    rw [induced_id]; exact HilbertableModel.toTopologicalSpace_eq.le

/-- Definitional unfolding of `IsHilbertable.modelEquiv`. -/
theorem modelEquiv_def (𝕜 : Type*) (E : Type u) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsHilbertable 𝕜 E] (x : E) :
    modelEquiv 𝕜 E x = HilbertableModel.ofVal x := rfl

@[simp, grind =] theorem modelEquiv_apply {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsHilbertable 𝕜 E] (x : E) :
    (modelEquiv 𝕜 E x).val = x := rfl

@[simp, grind =] theorem modelEquiv_symm_apply {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsHilbertable 𝕜 E] (y : HilbertableModel 𝕜 E) :
    (modelEquiv 𝕜 E).symm y = y.val := rfl

@[simp] theorem ofVal_modelEquiv_symm {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsHilbertable 𝕜 E] (y : HilbertableModel 𝕜 E) :
    HilbertableModel.ofVal ((modelEquiv 𝕜 E).symm y) = y := rfl

attribute [irreducible] HilbertableModel HilbertableModel.ofVal HilbertableModel.val modelEquiv

private theorem pullBackHilbert {𝕜 : Type*} [RCLike 𝕜] {M : Type u} {F : Type v}
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    [AddCommGroup F] [Module 𝕜 F] (φ : F ≃ₗ[𝕜] M) :
    ∃ (ng : NormedAddCommGroup F), ng.toAddCommGroup = ‹AddCommGroup F› ∧
      ng.toUniformSpace.toTopologicalSpace = TopologicalSpace.induced φ inferInstance ∧
      ∃ (ip : @InnerProductSpace 𝕜 F _ ng.toSeminormedAddCommGroup),
        (∀ (c : 𝕜) (x : F), @HSMul.hSMul 𝕜 F F (@instHSMul 𝕜 F ip.toSMul) c x = c • x) ∧
        @CompleteSpace F ng.toUniformSpace := by
  let cd : InnerProductSpace.Core 𝕜 F :=
    { inner := fun x y ↦ ⟪φ x, φ y⟫_𝕜
      conj_inner_symm := fun x y ↦ inner_conj_symm (φ x) (φ y)
      re_inner_nonneg := fun x ↦ by rw [← InnerProductSpace.norm_sq_eq_re_inner]; exact sq_nonneg _
      add_left := fun x y z ↦ by simp only [map_add, inner_add_left]
      smul_left := fun x y r ↦ by simp only [map_smul, inner_smul_left]
      definite := fun x hx ↦ φ.injective (by simpa using inner_self_eq_zero.mp hx) }
  let ngF : NormedAddCommGroup F := cd.toNormedAddCommGroup
  let _ : NormedAddCommGroup F := ngF
  have hnorm (x : F) : ‖x‖ = ‖φ x‖ := (norm_eq_sqrt_re_inner (φ x)).symm
  let φIso : F ≃ᵢ M := ⟨φ.toEquiv, Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; change ‖φ x - φ y‖ = ‖x - y‖; rw [← map_sub, hnorm]⟩
  exact ⟨ngF, rfl, φIso.toHomeomorph.isInducing.eq_induced, InnerProductSpace.ofCore cd.toCore,
    fun _ _ ↦ rfl, φIso.completeSpace_iff.mpr inferInstance⟩

/-- Transport of `IsHilbertable` along a continuous linear equivalence `e : F ≃L[𝕜] E`. -/
theorem of_continuousLinearEquiv {𝕜 : Type*} [RCLike 𝕜] {E : Type u} {F : Type v}
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] (e : F ≃L[𝕜] E) [IsHilbertable 𝕜 E] : IsHilbertable 𝕜 F := by
  let φ : F ≃L[𝕜] HilbertableModel 𝕜 E := e.trans (modelEquiv 𝕜 E)
  obtain ⟨ngF, had, htop, ipF, hsm, hcomp⟩ := pullBackHilbert φ.toLinearEquiv
  exact ⟨⟨ngF, had, htop.trans φ.toHomeomorph.isInducing.eq_induced.symm, ipF, hsm, hcomp⟩⟩

end IsHilbertable

/-- Characterization of `IsHilbertable 𝕜 E` via existence of `E ≃L[𝕜] H` for a Hilbert space `H`. -/
theorem isHilbertable_iff {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    IsHilbertable 𝕜 E ↔ ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H), Nonempty (E ≃L[𝕜] H) :=
  ⟨fun _ ↦ ⟨HilbertableModel 𝕜 E, inferInstance, inferInstance, inferInstance,
    ⟨IsHilbertable.modelEquiv 𝕜 E⟩⟩,
   fun ⟨_, ng, ip, hc, ⟨e⟩⟩ ↦ by
     let _ := ng; let _ := ip; let _ := hc; exact IsHilbertable.of_continuousLinearEquiv e⟩

section Stability
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Every closed submodule of a Hilbertable space is Hilbertable. -/
theorem IsHilbertable.submodule [IsHilbertable 𝕜 E] {W : Submodule 𝕜 E}
    (hW : IsClosed (W : Set E)) : IsHilbertable 𝕜 W := by
  let e := IsHilbertable.modelEquiv 𝕜 E
  have hW' : IsClosed ((W.map (e : E →ₗ[𝕜] HilbertableModel 𝕜 E)) : Set (HilbertableModel 𝕜 E)) :=
    by rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr hW
  have : CompleteSpace ↥(W.map (e : E →ₗ[𝕜] HilbertableModel 𝕜 E)) := hW'.completeSpace_coe
  exact IsHilbertable.of_continuousLinearEquiv (e.submoduleMap W)

/-- Closed submodules of a Hilbertable space are Hilbertable. -/
instance instIsHilbertableSubmodule [IsHilbertable 𝕜 E] (W : Submodule 𝕜 E)
    [hW : IsClosed (W : Set E)] : IsHilbertable 𝕜 W := IsHilbertable.submodule hW

/-- The quotient of a Hilbertable space by a closed submodule is Hilbertable. -/
theorem IsHilbertable.quotient [IsHilbertable 𝕜 E] {K : Submodule 𝕜 E}
    (hK : IsClosed (K : Set E)) : IsHilbertable 𝕜 (E ⧸ K) := by
  let e := IsHilbertable.modelEquiv 𝕜 E
  let K' : Submodule 𝕜 (HilbertableModel 𝕜 E) := K.map (e : E →ₗ[𝕜] HilbertableModel 𝕜 E)
  have : IsClosed (K' : Set (HilbertableModel 𝕜 E)) := by
    rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr hK
  have : CompleteSpace K' := ‹IsClosed (K' : Set _)›.completeSpace_coe
  let fwd : (E ⧸ K) →L[𝕜] (HilbertableModel 𝕜 E ⧸ K') :=
    K.liftQL (K'.mkQL ∘L (e : E →L[𝕜] HilbertableModel 𝕜 E)) fun x hx ↦ by
      change K'.mkQ (e x) = 0
      rw [mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.mem_map_of_mem hx
  let bwd : (HilbertableModel 𝕜 E ⧸ K') →L[𝕜] (E ⧸ K) :=
    K'.liftQL (K.mkQL ∘L (e.symm : HilbertableModel 𝕜 E →L[𝕜] E)) <| by
      rintro _ ⟨x, hx, rfl⟩; change K.mkQ (e.symm (e x)) = 0
      rw [e.symm_apply_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx
  exact IsHilbertable.of_continuousLinearEquiv <|
    ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (by ext q'; obtain ⟨y, rfl⟩ := K'.mkQ_surjective q'; simp [fwd, bwd])
    (by ext q; obtain ⟨x, rfl⟩ := K.mkQ_surjective q; simp [fwd, bwd])

/-- Quotients of Hilbertable spaces by closed submodules are Hilbertable. -/
instance instIsHilbertableQuotient [IsHilbertable 𝕜 E] (K : Submodule 𝕜 E)
    [hK : IsClosed (K : Set E)] : IsHilbertable 𝕜 (E ⧸ K) := IsHilbertable.quotient hK

/-- The product of two Hilbertable spaces is Hilbertable. -/
instance instIsHilbertableProd [IsHilbertable 𝕜 E] [IsHilbertable 𝕜 F] :
    IsHilbertable 𝕜 (E × F) :=
  IsHilbertable.of_continuousLinearEquiv <|
    (ContinuousLinearEquiv.prodCongr (IsHilbertable.modelEquiv 𝕜 E)
      (IsHilbertable.modelEquiv 𝕜 F)).trans
      (WithLp.prodContinuousLinearEquiv 2 𝕜 (HilbertableModel 𝕜 E) (HilbertableModel 𝕜 F)).symm

end Stability
end Hilbertable
end SpectralFlow

namespace ContinuousLinearEquiv
open SpectralFlow

/-- A continuous linear equivalence preserves and reflects `IsHilbertable`. -/
theorem isHilbertable_iff {𝕜 : Type*} [RCLike 𝕜]
    {E : Type u} {F : Type v} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (e : F ≃L[𝕜] E) :
    IsHilbertable 𝕜 F ↔ IsHilbertable 𝕜 E :=
  ⟨fun _ ↦ IsHilbertable.of_continuousLinearEquiv e.symm,
   fun _ ↦ IsHilbertable.of_continuousLinearEquiv e⟩

end ContinuousLinearEquiv

/-! ### Continuous bilinear forms of Fredholm type and the Riesz operator bridge -/

namespace ContinuousLinearMap

section BilinOps
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Restriction of a continuous bilinear form `Q : E →L[𝕜] E →L[𝕜] 𝕜` to a submodule `W`. -/
@[expose] def restrictBilin (Q : E →L[𝕜] E →L[𝕜] 𝕜) (W : Submodule 𝕜 E) : W →L[𝕜] W →L[𝕜] 𝕜 :=
  (W.subtypeL.precomp 𝕜) ∘L Q ∘L W.subtypeL

/-- Definitional unfolding of `ContinuousLinearMap.restrictBilin`. -/
theorem restrictBilin_def (Q : E →L[𝕜] E →L[𝕜] 𝕜) (W : Submodule 𝕜 E) :
    Q.restrictBilin W = (W.subtypeL.precomp 𝕜) ∘L Q ∘L W.subtypeL := rfl

@[simp, grind =] theorem restrictBilin_apply (Q : E →L[𝕜] E →L[𝕜] 𝕜) (W : Submodule 𝕜 E)
    (u v : W) : Q.restrictBilin W u v = Q u v := rfl

@[simp] theorem toBilinForm_restrictBilin (Q : E →L[𝕜] E →L[𝕜] 𝕜) (W : Submodule 𝕜 E) :
    (Q.restrictBilin W).toBilinForm = Q.toBilinForm.restrict W := by ext u v; rfl

/-- Symmetry of a continuous bilinear form is preserved by `restrictBilin`. -/
theorem isSymm_toBilinForm_restrictBilin {Q : E →L[𝕜] E →L[𝕜] 𝕜} (hQ : Q.toBilinForm.IsSymm)
    (W : Submodule 𝕜 E) : (Q.restrictBilin W).toBilinForm.IsSymm := by
  rw [toBilinForm_restrictBilin]; exact hQ.restrict W

/-- Alternatingness of a continuous bilinear form is preserved by `restrictBilin`. -/
theorem isAlt_toBilinForm_restrictBilin {Q : E →L[𝕜] E →L[𝕜] 𝕜} (hQ : Q.toBilinForm.IsAlt)
    (W : Submodule 𝕜 E) : (Q.restrictBilin W).toBilinForm.IsAlt := fun u ↦ hQ u

/-- Pullback (congruence) of `Q : E →L[𝕜] E →L[𝕜] 𝕜` along `e : F ≃L[𝕜] E`. -/
@[expose] def congrBilin (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) : F →L[𝕜] F →L[𝕜] 𝕜 :=
  ((e : F →L[𝕜] E).precomp 𝕜) ∘L Q ∘L (e : F →L[𝕜] E)

/-- Definitional unfolding of `ContinuousLinearMap.congrBilin`. -/
theorem congrBilin_def (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    Q.congrBilin e = ((e : F →L[𝕜] E).precomp 𝕜) ∘L Q ∘L (e : F →L[𝕜] E) := rfl

@[simp, grind =] theorem congrBilin_apply (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) (u v : F) :
    Q.congrBilin e u v = Q (e u) (e v) := rfl

@[simp] theorem congrBilin_refl (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    Q.congrBilin (ContinuousLinearEquiv.refl 𝕜 E) = Q := by ext u v; rfl

@[simp] theorem congrBilin_congrBilin (e₁ : F ≃L[𝕜] E) (e₂ : G ≃L[𝕜] F) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    (Q.congrBilin e₁).congrBilin e₂ = Q.congrBilin (e₂.trans e₁) := by ext u v; rfl

private def precompEquiv (e : F ≃L[𝕜] E) : (E →L[𝕜] 𝕜) ≃L[𝕜] (F →L[𝕜] 𝕜) :=
  ContinuousLinearEquiv.ofContinuousLinearMap ((e : F →L[𝕜] E).precomp 𝕜)
    ((e.symm : E →L[𝕜] F).precomp 𝕜) (by ext ψ y; simp) (by ext φ x; simp)

private theorem congrBilin_eq_precompEquiv (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    Q.congrBilin e =
      ((precompEquiv e : (E →L[𝕜] 𝕜) →L[𝕜] (F →L[𝕜] 𝕜)) ∘L Q) ∘L (e : F →L[𝕜] E) := rfl

@[simp] theorem isFredholm_congrBilin_iff (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    (Q.congrBilin e).IsFredholm ↔ Q.IsFredholm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert (h.equiv_comp (precompEquiv e).symm).comp_equiv e.symm using 1
    ext x y; simp [precompEquiv]
  · rw [congrBilin_eq_precompEquiv]; exact (h.equiv_comp (precompEquiv e)).comp_equiv e

@[simp] theorem isInvertible_congrBilin_iff (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    (Q.congrBilin e).IsInvertible ↔ Q.IsInvertible := by
  rw [congrBilin_eq_precompEquiv, isInvertible_comp_equiv, isInvertible_equiv_comp]

@[simp] theorem ker_congrBilin (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    (Q.congrBilin e).ker = Q.ker.comap (e : F →ₗ[𝕜] E) := by
  ext u; simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.ext_iff,
    congrBilin_apply, zero_apply, coe_coe]
  exact ⟨fun h y ↦ by simpa using h (e.symm y), fun h v ↦ h (e v)⟩

@[simp] theorem orthogonal_toBilinForm_congrBilin (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜)
    (W : Submodule 𝕜 F) : (Q.congrBilin e).toBilinForm.orthogonal W =
      (Q.toBilinForm.orthogonal (W.map (e : F →ₗ[𝕜] E))).comap (e : F →ₗ[𝕜] E) := by
  ext x; simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_comap, Submodule.mem_map,
    toBilinForm_apply, congrBilin_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

@[simp] theorem isSymm_toBilinForm_congrBilin_iff (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    (Q.congrBilin e).toBilinForm.IsSymm ↔ Q.toBilinForm.IsSymm := by
  simp only [isSymm_toBilinForm_iff, congrBilin_apply]
  exact ⟨fun h x y ↦ by simpa using h (e.symm x) (e.symm y), fun h u v ↦ h (e u) (e v)⟩

@[simp] theorem isAlt_toBilinForm_congrBilin_iff (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) :
    (Q.congrBilin e).toBilinForm.IsAlt ↔ Q.toBilinForm.IsAlt :=
  ⟨fun h x ↦ by simpa using h (e.symm x), fun h u ↦ h (e u)⟩

/-- Compatibility of `restrictBilin` with `congrBilin`. -/
theorem restrictBilin_congrBilin (e : F ≃L[𝕜] E) (Q : E →L[𝕜] E →L[𝕜] 𝕜) (W : Submodule 𝕜 F) :
    (Q.congrBilin e).restrictBilin W = (Q.restrictBilin (W.map (e : F →ₗ[𝕜] E))).congrBilin
      (ContinuousLinearEquiv.submoduleMap e W) := by ext u v; rfl

end BilinOps

section RieszBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (H) in
/-- The real Fréchet-Riesz equivalence `H ≃L[ℝ] StrongDual ℝ H`. -/
@[expose] def realRieszEquiv : H ≃L[ℝ] StrongDual ℝ H where
  toLinearEquiv :=
    { toFun := InnerProductSpace.toDual ℝ H
      invFun := (InnerProductSpace.toDual ℝ H).symm
      left_inv := (InnerProductSpace.toDual ℝ H).left_inv
      right_inv := (InnerProductSpace.toDual ℝ H).right_inv
      map_add' := map_add (InnerProductSpace.toDual ℝ H)
      map_smul' := fun _ _ ↦ by simp }
  continuous_toFun := (InnerProductSpace.toDual ℝ H).continuous
  continuous_invFun := (InnerProductSpace.toDual ℝ H).symm.continuous

/-- Bounded Riesz operator `Q.rieszOp : H →L[ℝ] H` satisfying `⟪Q.rieszOp x, y⟫_ℝ = Q x y`. -/
@[expose] def rieszOp (Q : H →L[ℝ] H →L[ℝ] ℝ) : H →L[ℝ] H :=
  ((realRieszEquiv H).symm : StrongDual ℝ H →L[ℝ] H) ∘L Q

/-- Definitional unfolding of `ContinuousLinearMap.rieszOp`. -/
theorem rieszOp_def (Q : H →L[ℝ] H →L[ℝ] ℝ) :
    Q.rieszOp = ((realRieszEquiv H).symm : StrongDual ℝ H →L[ℝ] H) ∘L Q := rfl

@[simp, grind =] theorem inner_rieszOp_left (Q : H →L[ℝ] H →L[ℝ] ℝ) (x y : H) :
    ⟪Q.rieszOp x, y⟫_ℝ = Q x y := InnerProductSpace.toDual_symm_apply

/-- Continuous bilinear form `A.bilinOfOp` associated to `A : H →L[ℝ] H`. -/
@[expose] def bilinOfOp (A : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ :=
  (realRieszEquiv H : H →L[ℝ] StrongDual ℝ H) ∘L A

/-- Definitional unfolding of `ContinuousLinearMap.bilinOfOp`. -/
theorem bilinOfOp_def (A : H →L[ℝ] H) :
    A.bilinOfOp = (realRieszEquiv H : H →L[ℝ] StrongDual ℝ H) ∘L A := rfl

@[simp, grind =] theorem bilinOfOp_apply (A : H →L[ℝ] H) (x y : H) :
    A.bilinOfOp x y = ⟪A x, y⟫_ℝ := rfl

@[simp] theorem bilinOfOp_rieszOp (Q : H →L[ℝ] H →L[ℝ] ℝ) : Q.rieszOp.bilinOfOp = Q := by
  ext x y; simp

@[simp] theorem rieszOp_bilinOfOp (A : H →L[ℝ] H) : A.bilinOfOp.rieszOp = A := by
  ext x; exact ext_inner_right ℝ fun y ↦ by simp

@[simp] theorem isFredholm_rieszOp_iff (Q : H →L[ℝ] H →L[ℝ] ℝ) :
    Q.rieszOp.IsFredholm ↔ Q.IsFredholm := isFredholm_equiv_comp (f' := (realRieszEquiv H).symm)

@[simp] theorem isInvertible_rieszOp_iff (Q : H →L[ℝ] H →L[ℝ] ℝ) :
    Q.rieszOp.IsInvertible ↔ Q.IsInvertible :=
  isInvertible_equiv_comp (e := (realRieszEquiv H).symm)

@[simp] theorem ker_rieszOp (Q : H →L[ℝ] H →L[ℝ] ℝ) : Q.rieszOp.ker = Q.ker := by
  ext x; exact (realRieszEquiv H).symm.map_eq_zero_iff

@[simp] theorem isSelfAdjoint_rieszOp_iff (Q : H →L[ℝ] H →L[ℝ] ℝ) :
    IsSelfAdjoint Q.rieszOp ↔ Q.toBilinForm.IsSymm := by
  rw [isSelfAdjoint_iff', isSymm_toBilinForm_iff]
  refine ⟨fun h x y ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_⟩
  · rw [← inner_rieszOp_left, ← h, adjoint_inner_left, real_inner_comm, inner_rieszOp_left]
  · rw [adjoint_inner_left, real_inner_comm, inner_rieszOp_left, inner_rieszOp_left, h y x]

/-- The Riesz operator of `Q` is skew-adjoint if and only if `Q` is skew-symmetric. -/
theorem adjoint_rieszOp_eq_neg_iff (Q : H →L[ℝ] H →L[ℝ] ℝ) :
    adjoint Q.rieszOp = -Q.rieszOp ↔ ∀ x y, Q x y = -Q y x := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_⟩
  · calc Q x y = ⟪Q.rieszOp x, y⟫_ℝ := (inner_rieszOp_left Q x y).symm
      _ = -⟪adjoint Q.rieszOp x, y⟫_ℝ := by rw [h, neg_apply, inner_neg_left, neg_neg]
      _ = -Q y x := by rw [adjoint_inner_left, real_inner_comm, inner_rieszOp_left]
  · rw [adjoint_inner_left, neg_apply, inner_neg_left, real_inner_comm,
      inner_rieszOp_left, inner_rieszOp_left, h x y, neg_neg]

private theorem rieszOp_restrictBilin_eq (Q : H →L[ℝ] H →L[ℝ] ℝ) (W : Submodule ℝ H)
    (hW : IsClosed (W : Set H)) :
    let _ : CompleteSpace W := hW.completeSpace_coe
    (Q.restrictBilin W).rieszOp = W.orthogonalProjectionOnto ∘L Q.rieszOp ∘L W.subtypeL := by
  have : CompleteSpace W := hW.completeSpace_coe
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [inner_rieszOp_left, restrictBilin_apply, ← inner_rieszOp_left Q (u : H) (v : H),
    comp_apply, comp_apply, Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr v.property,
    Submodule.coe_subtypeL, Submodule.coe_subtype]

end RieszBridge

section HilbertableFredholmBilin
open SpectralFlow
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]

/-- On a real Hilbertable normed space `E`, `Q` is Fredholm iff `(Q.congrBilin e).rieszOp` is
Fredholm for some real Hilbert space `H` and `e : H ≃L[ℝ] E`. -/
theorem isFredholm_iff_exists_rieszOp (Q : E →L[ℝ] E →L[ℝ] ℝ) :
    Q.IsFredholm ↔ ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (e : H ≃L[ℝ] E), (Q.congrBilin e).rieszOp.IsFredholm := by
  refine ⟨fun hQ ↦ ⟨HilbertableModel ℝ E, inferInstance, inferInstance, inferInstance,
    (IsHilbertable.modelEquiv ℝ E).symm, ?_⟩, fun ⟨_, ng, ip, hc, e, hF⟩ ↦ ?_⟩
  · rwa [isFredholm_rieszOp_iff, isFredholm_congrBilin_iff]
  · let _ := ng; let _ := ip; let _ := hc
    rwa [isFredholm_rieszOp_iff, isFredholm_congrBilin_iff] at hF

/-- On a real Hilbertable normed space `E`, `Q` is Fredholm iff `(Q.congrBilin e).rieszOp` is
Fredholm for every real Hilbert space `H` and `e : H ≃L[ℝ] E`. -/
theorem isFredholm_iff_forall_rieszOp (Q : E →L[ℝ] E →L[ℝ] ℝ) :
    Q.IsFredholm ↔ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (e : H ≃L[ℝ] E), (Q.congrBilin e).rieszOp.IsFredholm :=
  ⟨fun hQ _ _ _ _ e ↦ by rwa [isFredholm_rieszOp_iff, isFredholm_congrBilin_iff],
   fun h ↦ by
     have hM := h (HilbertableModel ℝ E) (IsHilbertable.modelEquiv ℝ E).symm
     rwa [isFredholm_rieszOp_iff, isFredholm_congrBilin_iff] at hM⟩

private theorem eq_zero_comm_of_symm_or_skew {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V →L[ℝ] V →L[ℝ] ℝ} (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x) {x y : V} :
    Q x y = 0 ↔ Q y x = 0 := by
  rcases hs with hsym | hskew
  · rw [isSymm_toBilinForm_iff.mp hsym x y]
  · refine ⟨fun h ↦ ?_, fun h ↦ by rw [hskew x y, h, neg_zero]⟩; have := hskew y x; linarith

private theorem index_rieszOp_eq_zero_of_symm_or_skew {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x) : Q.rieszOp.index = 0 := by
  refine index_eq_zero_of_ker_adjoint_eq ((isFredholm_rieszOp_iff Q).mpr hQ) ?_
  rcases hs with hsym | hskew
  · rw [((isSelfAdjoint_rieszOp_iff Q).mpr hsym).adjoint_eq]
  · rw [(adjoint_rieszOp_eq_neg_iff Q).mpr hskew]; ext x; simp

/-- A non-degenerate (`Q.ker = ⊥`) Fredholm symmetric or skew-symmetric continuous bilinear form on
a real Hilbertable space is invertible (strongly non-degenerate). -/
theorem IsFredholm.isInvertible_of_ker_eq_bot {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x) (hker : Q.ker = ⊥) : Q.IsInvertible := by
  let e := (IsHilbertable.modelEquiv ℝ E).symm
  let Q' := Q.congrBilin e
  have hQ' : Q'.IsFredholm := (isFredholm_congrBilin_iff e Q).mpr hQ
  have hs' : Q'.toBilinForm.IsSymm ∨ ∀ x y, Q' x y = -Q' y x :=
    hs.imp (fun h ↦ (isSymm_toBilinForm_congrBilin_iff e Q).mpr h) (fun h u v ↦ h (e u) (e v))
  have hker' : Q'.rieszOp.ker = ⊥ := by
    rw [ker_rieszOp, ker_congrBilin, hker, Submodule.comap_bot, LinearEquiv.ker]
  have hInvT := ((isFredholm_rieszOp_iff Q').mpr hQ').isInvertible_of_injective_of_index_eq_zero
    (LinearMap.ker_eq_bot.mp hker') (index_rieszOp_eq_zero_of_symm_or_skew hQ' hs')
  rwa [isInvertible_rieszOp_iff, isInvertible_congrBilin_iff] at hInvT

private theorem isFredholm_comp_proj_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    {W : Submodule ℝ H} (hW : IsClosed (W : Set H)) [W.CoFG] :
    let _ : CompleteSpace W := hW.completeSpace_coe
    (W.orthogonalProjectionOnto ∘L Q.rieszOp).IsFredholm ∧ (Q.restrictBilin W).IsFredholm := by
  have : CompleteSpace W := hW.completeSpace_coe
  have : FiniteDimensional ℝ Wᗮ := W.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  have hPT := (Submodule.isFredholm_projectionOntoL W.isTopCompl_orthogonal).comp
    ((isFredholm_rieszOp_iff Q).mpr hQ)
  refine ⟨hPT, ?_⟩; rw [← isFredholm_rieszOp_iff, rieszOp_restrictBilin_eq Q W hW, ← comp_assoc]
  exact hPT.comp (Submodule.isFredholm_subtypeL hW)

/-- If `Q` is a Fredholm bilinear form on a real Hilbertable space `E`, its restriction
`Q.restrictBilin W` to any closed finite-codimensional subspace `W` is again Fredholm. -/
theorem IsFredholm.restrictBilin {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) [W.CoFG] : (Q.restrictBilin W).IsFredholm := by
  let e := (IsHilbertable.modelEquiv ℝ E).symm
  let W' : Submodule ℝ (HilbertableModel ℝ E) := W.map (e.symm : E →ₗ[ℝ] _)
  have hW' : IsClosed (W' : Set (HilbertableModel ℝ E)) := by
    rw [Submodule.map_coe]; exact e.symm.toHomeomorph.isClosed_image.mpr hW
  have : FiniteDimensional ℝ (HilbertableModel ℝ E ⧸ W') :=
    (Submodule.Quotient.equiv W W' e.symm.toLinearEquiv rfl).finiteDimensional
  have hResM := (isFredholm_comp_proj_hilbert ((isFredholm_congrBilin_iff e Q).mpr hQ) hW').2
  have heq : (Q.congrBilin e).restrictBilin W' =
      (Q.restrictBilin W).congrBilin (ContinuousLinearEquiv.submoduleMap e.symm W).symm := by
    ext u v; change Q (e u.val) (e v.val) = Q (e.symm.symm u.val) (e.symm.symm v.val); simp
  rwa [heq, isFredholm_congrBilin_iff] at hResM

/-- If `Q` is a Fredholm symmetric or skew-symmetric continuous bilinear form on a real Hilbertable
space `E`, then for any closed `CoFG` subspace `W`, `Q.toBilinForm.orthogonal W` is
finite-dimensional. -/
theorem IsFredholm.finiteDimensional_orthogonal {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) [W.CoFG] :
    FiniteDimensional ℝ ↥(Q.toBilinForm.orthogonal W) := by
  let e := (IsHilbertable.modelEquiv ℝ E).symm
  let Q' := Q.congrBilin e
  let W' : Submodule ℝ (HilbertableModel ℝ E) := W.map (e.symm : E →ₗ[ℝ] _)
  have hW' : IsClosed (W' : Set (HilbertableModel ℝ E)) := by
    rw [Submodule.map_coe]; exact e.symm.toHomeomorph.isClosed_image.mpr hW
  have : CompleteSpace W' := hW'.completeSpace_coe
  have : FiniteDimensional ℝ (HilbertableModel ℝ E ⧸ W') :=
    (Submodule.Quotient.equiv W W' e.symm.toLinearEquiv rfl).finiteDimensional
  have hs' : Q'.toBilinForm.IsSymm ∨ ∀ x y, Q' x y = -Q' y x :=
    hs.imp (fun h ↦ (isSymm_toBilinForm_congrBilin_iff e Q).mpr h) (fun h u v ↦ h (e u) (e v))
  have horth_eq : Q'.toBilinForm.orthogonal W' =
      (W'.orthogonalProjectionOnto ∘L Q'.rieszOp).ker := by
    ext x; rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker, coe_coe, comp_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
    refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ (eq_zero_comm_of_symm_or_skew hs').mp ?_⟩
    · rw [real_inner_comm, inner_rieszOp_left]
      exact (eq_zero_comm_of_symm_or_skew hs').mpr (h w hw)
    · rw [← inner_rieszOp_left, real_inner_comm]; exact h w hw
  have hfinM : FiniteDimensional ℝ ↥(Q'.toBilinForm.orthogonal W') := horth_eq ▸
    (isFredholm_comp_proj_hilbert ((isFredholm_congrBilin_iff e Q).mpr hQ) hW').1.finite_ker
  have hmap : Q'.toBilinForm.orthogonal W' =
      (Q.toBilinForm.orthogonal W).map (e.symm.toLinearEquiv : E →ₗ[ℝ] HilbertableModel ℝ E) := by
    rw [orthogonal_toBilinForm_congrBilin, Submodule.comap_equiv_eq_map_symm]
    congr 1; ext y; simp [W']
  have : FiniteDimensional ℝ
      ↥((Q.toBilinForm.orthogonal W).map (e.symm.toLinearEquiv : E →ₗ[ℝ] HilbertableModel ℝ E)) :=
    hmap ▸ hfinM
  exact (e.symm.toLinearEquiv.submoduleMap (Q.toBilinForm.orthogonal W)).symm.finiteDimensional

/-- If `Q` is a Fredholm symmetric or skew-symmetric continuous bilinear form on a real Hilbertable
space `E` and `W` is a closed `CoFG` subspace disjoint from `Q.toBilinForm.orthogonal W`, then
`Q.restrictBilin W` is invertible. -/
theorem IsFredholm.isInvertible_restrictBilin_of_disjoint {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ : Q.IsFredholm) (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) [W.CoFG]
    (hdisj : Disjoint W (Q.toBilinForm.orthogonal W)) : (Q.restrictBilin W).IsInvertible := by
  have : IsClosed (W : Set E) := hW
  have hsW : (Q.restrictBilin W).toBilinForm.IsSymm ∨
      ∀ u v : W, Q.restrictBilin W u v = -Q.restrictBilin W v u :=
    hs.imp (fun h ↦ isSymm_toBilinForm_restrictBilin h W) (fun h u v ↦ h u v)
  refine IsFredholm.isInvertible_of_ker_eq_bot (hQ.restrictBilin hW) hsW ?_
  rw [Submodule.eq_bot_iff]; intro u hu
  have hu_orth : (u : E) ∈ Q.toBilinForm.orthogonal W := fun w hw ↦
    (eq_zero_comm_of_symm_or_skew hs).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp hu) ⟨w, hw⟩)
  exact Subtype.ext (hdisj.le_bot ⟨u.property, hu_orth⟩)

/-- If `Q` is a Fredholm symmetric or skew-symmetric continuous bilinear form on a real Hilbertable
space `E` and `W` is a closed `CoFG` subspace disjoint from `Q.toBilinForm.orthogonal W`, then `W`
and `Q.toBilinForm.orthogonal W` are topological complements in `E`. -/
theorem IsFredholm.isTopCompl_orthogonal_of_disjoint {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ : Q.IsFredholm) (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) [W.CoFG]
    (hdisj : Disjoint W (Q.toBilinForm.orthogonal W)) :
    W.IsTopCompl (Q.toBilinForm.orthogonal W) := by
  have hInv := hQ.isInvertible_restrictBilin_of_disjoint hs hW hdisj
  let Φ : E →L[ℝ] (W →L[ℝ] ℝ) := (W.subtypeL.precomp ℝ) ∘L Q
  let P : E →L[ℝ] W := (Q.restrictBilin W).inverse ∘L Φ
  have hP_ker : P.ker = Q.toBilinForm.orthogonal W := by
    ext x; rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
    change (Q.restrictBilin W).inverse (Φ x) = 0 ↔ ∀ n ∈ W, Q n x = 0
    rw [← map_zero (Q.restrictBilin W).inverse, hInv.inverse.injective.eq_iff,
      ContinuousLinearMap.ext_iff]
    exact ⟨fun h n hn ↦ (eq_zero_comm_of_symm_or_skew hs).mp (h ⟨n, hn⟩),
      fun h w ↦ (eq_zero_comm_of_symm_or_skew hs).mpr (h w.val w.property)⟩
  exact hP_ker ▸ P.isTopCompl_of_proj fun u ↦ hInv.inverse_apply_self u

end HilbertableFredholmBilin
end ContinuousLinearMap

/-! ### Finite-codimensional Grassmannian and Banach graph charts -/

namespace SpectralFlow

/-- The *finite-codimensional Grassmannian* of closed subspaces `W ≤ E` with `rank (E ⧸ W) = k`. -/
@[expose] def CodimGrassmannian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Type _ := {W : Submodule ℝ E // IsClosed (W : Set E) ∧ Module.rank ℝ (E ⧸ W) = (k : Cardinal)}

/-- The *finite-dimensional Grassmannian* of `k`-dimensional subspaces `U ≤ H`. -/
@[expose] def DimGrassmannian (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (k : ℕ) :
    Type _ := {U : Submodule ℝ H // Module.rank ℝ U = (k : Cardinal)}

namespace DimGrassmannian
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

/-- Extensionality for `DimGrassmannian H k`. -/
@[ext] theorem ext {U₁ U₂ : DimGrassmannian H k} (h : U₁.val = U₂.val) : U₁ = U₂ := Subtype.ext h

/-- Every subspace in `DimGrassmannian H k` is finite-dimensional. -/
instance instFiniteDimensionalVal (U : DimGrassmannian H k) : FiniteDimensional ℝ U.val :=
  FiniteDimensional.of_rank_eq_nat U.property

@[simp] theorem rank_val (U : DimGrassmannian H k) : Module.rank ℝ U.val = (k : Cardinal) :=
  U.property

@[simp] theorem finrank_val (U : DimGrassmannian H k) : Module.finrank ℝ U.val = k :=
  Module.finrank_eq_of_rank_eq U.property

/-- Every subspace in `DimGrassmannian H k` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionVal (U : DimGrassmannian H k) :
    U.val.HasOrthogonalProjection :=
  let _ : CompleteSpace U.val := FiniteDimensional.completeSpace ℝ U.val; inferInstance

/-- Operator-norm topology on `DimGrassmannian H k` induced by `U ↦ U.1.starProjection`. -/
instance instTopologicalSpace : TopologicalSpace (DimGrassmannian H k) :=
  TopologicalSpace.induced (fun U : DimGrassmannian H k ↦ U.val.starProjection) inferInstance

/-- The orthogonal projection map `U ↦ U.1.starProjection` is a topological embedding. -/
theorem isEmbedding_starProjection :
    Topology.IsEmbedding (fun U : DimGrassmannian H k ↦ U.val.starProjection) :=
  ⟨⟨rfl⟩, fun U₁ U₂ h ↦ ext <| by
    have h' : U₁.val.starProjection = U₂.val.starProjection := h
    rw [← Submodule.range_starProjection U₁.val, ← Submodule.range_starProjection U₂.val, h']⟩

end DimGrassmannian

namespace CodimGrassmannian

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- Extensionality for `CodimGrassmannian E k`. -/
@[ext] theorem ext {W₁ W₂ : CodimGrassmannian E k} (h : W₁.val = W₂.val) : W₁ = W₂ := Subtype.ext h

/-- Exact cardinal-rank equivalence avoiding `finrank = 0` junk at `k = 0`. -/
@[simp] theorem cofg_and_finrank_iff {W : Submodule ℝ E} :
    Module.rank ℝ (E ⧸ W) = (k : Cardinal) ↔ W.CoFG ∧ Module.finrank ℝ (E ⧸ W) = k := by
  refine ⟨fun h ↦ ⟨FiniteDimensional.of_rank_eq_nat h, Module.finrank_eq_of_rank_eq h⟩,
    fun ⟨hfin, hfr⟩ ↦ ?_⟩
  let _ : Module.Finite ℝ (E ⧸ W) := hfin; rw [← Module.finrank_eq_rank, hfr]

/-- Every subspace in `CodimGrassmannian E k` is closed. -/
instance instIsClosedVal (W : CodimGrassmannian E k) : IsClosed (W.val : Set E) := W.property.1

/-- Every quotient `E ⧸ W.1` for `W : CodimGrassmannian E k` is finite-dimensional. -/
instance instFiniteDimensionalQuotient (W : CodimGrassmannian E k) :
    FiniteDimensional ℝ (E ⧸ W.val) := ((cofg_and_finrank_iff (W := W.val) (k :=
      k)).mp W.property.2).1

@[simp] theorem rank_quotient (W : CodimGrassmannian E k) :
    Module.rank ℝ (E ⧸ W.val) = (k : Cardinal) := W.property.2

@[simp] theorem finrank_quotient (W : CodimGrassmannian E k) : Module.finrank ℝ (E ⧸ W.val) = k :=
  ((cofg_and_finrank_iff (W := W.val) (k := k)).mp W.property.2).2

private theorem rank_eq_nat_of_linearEquiv {M₁ : Type u} {M₂ : Type v}
    [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂]
    (e : M₁ ≃ₗ[ℝ] M₂) {m : ℕ} (hm : Module.rank ℝ M₁ = (m : Cardinal)) :
    Module.rank ℝ M₂ = (m : Cardinal) := by
  have h := e.lift_rank_eq; rw [hm, Cardinal.lift_natCast] at h
  exact Cardinal.lift_inj.mp (h.symm.trans (Cardinal.lift_natCast m).symm)

/-- Functorial action of `e : E ≃L[ℝ] F` on `CodimGrassmannian`. -/
def mapEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    CodimGrassmannian E k ≃ CodimGrassmannian F k where
  toFun W := ⟨W.val.map (e : E →ₗ[ℝ] F),
    by rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr W.property.1,
    rank_eq_nat_of_linearEquiv (Submodule.Quotient.equiv W.val _ e.toLinearEquiv rfl) W.property.2⟩
  invFun W' := ⟨W'.val.map (e.symm : F →ₗ[ℝ] E),
    by rw [Submodule.map_coe]; exact e.symm.toHomeomorph.isClosed_image.mpr W'.property.1,
    rank_eq_nat_of_linearEquiv
      (Submodule.Quotient.equiv W'.val _ e.symm.toLinearEquiv rfl) W'.property.2⟩
  left_inv W := by ext x; simp
  right_inv W' := by ext y; simp

@[simp] theorem coe_mapEquiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (W : CodimGrassmannian E k) : (mapEquiv e W).val = W.val.map (e : E →ₗ[ℝ] F) :=
  by rfl

@[simp] theorem mapEquiv_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    (mapEquiv (k := k) e).symm = mapEquiv e.symm := by ext W x; rfl

/-- The graph submodule `{u + f u | u ∈ W₀}` associated to `f : W₀ →L[ℝ] C`. -/
@[expose] def graphSubmodule {W₀ C : Submodule ℝ E} (f : W₀ →L[ℝ] C) : Submodule ℝ E :=
  (W₀.subtypeL + C.subtypeL ∘L f).range

/-- Definitional unfolding of `CodimGrassmannian.graphSubmodule`. -/
theorem graphSubmodule_def {W₀ C : Submodule ℝ E} (f : W₀ →L[ℝ] C) :
    graphSubmodule f = (W₀.subtypeL + C.subtypeL ∘L f).range := rfl

@[simp, grind =] theorem mem_graphSubmodule_iff {W₀ C : Submodule ℝ E} (f : W₀ →L[ℝ] C) (x : E) :
    x ∈ graphSubmodule f ↔ ∃ u : W₀, (u : E) + (f u : E) = x := Iff.rfl

@[simp] theorem graphSubmodule_zero (W₀ C : Submodule ℝ E) :
    graphSubmodule (0 : W₀ →L[ℝ] C) = W₀ := by ext x; simp

end Basic

section HilbertCharts
open ContinuousLinearMap

private theorem continuousAt_inverse_endo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {T : G →L[ℝ] G} (hT : T.IsInvertible) :
    ContinuousAt ContinuousLinearMap.inverse T := by
  by_cases hG : Subsingleton G
  · exact (continuous_const (y := (0 : G →L[ℝ] G)).congr fun (x : G →L[ℝ] G) ↦
      Subsingleton.elim (0 : G →L[ℝ] G) (ContinuousLinearMap.inverse x)).continuousAt
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hG
    obtain ⟨e, rfl⟩ := hT; rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt ((ContinuousLinearEquiv.unitsEquiv ℝ G).symm e)

private theorem isTopCompl_of_isCompl_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W C : Submodule ℝ E} (hW : IsClosed (W : Set E)) [FiniteDimensional ℝ C]
    (hWC : IsCompl W C) : W.IsTopCompl C := by
  have : CompleteSpace W := hW.completeSpace_coe
  have : CompleteSpace C := FiniteDimensional.completeSpace ℝ C
  have hbij : Function.Bijective (W.subtypeL.coprod C.subtypeL) :=
    (W.prodEquivOfIsCompl C hWC).bijective
  let eqv : (W × C) ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (W.subtypeL.coprod C.subtypeL)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine hWC.isTopCompl_iff_projectionOnto.mpr ?_
  have heq : ⇑(W.projectionOnto C hWC) = ⇑(fst ℝ W C ∘L (eqv.symm : E →L[ℝ] W × C)) := by
    funext x; obtain ⟨⟨w, c⟩, rfl⟩ := eqv.surjective x
    have hS : eqv (w, c) = (w : E) + (c : E) := rfl
    have hfst : (fst ℝ W C ∘L (eqv.symm : E →L[ℝ] W × C)) (eqv (w, c)) = w := by simp
    rw [hfst, hS, map_add, Submodule.projectionOnto_apply_left,
      Submodule.projectionOnto_apply_of_mem_right hWC c.property, add_zero]
  rw [heq]; exact (fst ℝ W C ∘L (eqv.symm : E →L[ℝ] W × C)).continuous

private theorem eq_of_le_of_isCompl {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B C : Submodule ℝ E} (hle : A ≤ B) (hAC : IsCompl A C) (hBC : IsCompl B C) : A = B := by
  refine le_antisymm hle fun b hb ↦ ?_
  have hbtop : b ∈ A ⊔ C := by rw [hAC.sup_eq_top]; trivial
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hbtop
  have hc0 : c = 0 := hBC.disjoint.le_bot ⟨by simpa using B.sub_mem hb (hle ha), hc⟩
  simpa [hc0] using ha

private theorem isCompl_iff_disjoint_of_finrank_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W C : Submodule ℝ E} [W.CoFG] [FiniteDimensional ℝ C]
    (hdim : Module.finrank ℝ C = Module.finrank ℝ (E ⧸ W)) : IsCompl W C ↔ Disjoint W C := by
  refine ⟨IsCompl.disjoint, fun hdisj ↦ ?_⟩
  let φ : C →ₗ[ℝ] E ⧸ W := W.mkQ ∘ₗ C.subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have hcW : (c : E) ∈ W := by
      simpa [φ, Submodule.Quotient.mk_eq_zero] using LinearMap.mem_ker.mp hc
    exact Subtype.ext (hdisj.le_bot ⟨hcW, c.property⟩)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  refine ⟨hdisj, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  obtain ⟨c, hc⟩ := hsurj (W.mkQ x)
  have hxW : x - (c : E) ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero]; change W.mkQ x - φ c = 0; rw [hc, sub_self]
  rw [← sub_add_cancel x (c : E)]; exact Submodule.add_mem_sup hxW c.property

private def shearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W₀ C : Submodule ℝ E} (hTop : W₀.IsTopCompl C) (f : W₀ →L[ℝ] C) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ E + C.subtypeL ∘L f ∘L W₀.projectionOntoL C hTop)
    (ContinuousLinearMap.id ℝ E - C.subtypeL ∘L f ∘L W₀.projectionOntoL C hTop)
    (by ext x; simp [Submodule.projectionOntoL_apply_right])
    (by ext x; simp [Submodule.projectionOntoL_apply_right])

private theorem map_shearEquiv_eq_graphSubmodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W₀ C : Submodule ℝ E} (hTop : W₀.IsTopCompl C) (f : W₀ →L[ℝ] C) :
    W₀.map (shearEquiv hTop f : E →ₗ[ℝ] E) = graphSubmodule f := by
  ext x; simp only [Submodule.mem_map, mem_graphSubmodule_iff]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ ⟨⟨u, hu⟩, ?_⟩, fun ⟨u, hux⟩ ↦ ⟨u.val, u.property, ?_⟩⟩
  · have hshe : (shearEquiv hTop f : E →ₗ[ℝ] E) u = u + f ⟨u, hu⟩ := by
      change (shearEquiv hTop f) u = _
      simp [shearEquiv, Submodule.projectionOntoL_apply_left hTop ⟨u, hu⟩]
    rwa [hshe] at hux
  · have hshe : (shearEquiv hTop f : E →ₗ[ℝ] E) (u : E) = (u : E) + f u := by
      change (shearEquiv hTop f) (u : E) = _
      simp [shearEquiv, Submodule.projectionOntoL_apply_left hTop u]
    rwa [hshe]

private theorem map_compl_shearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W₀ C : Submodule ℝ E} (hTop : W₀.IsTopCompl C) (f : W₀ →L[ℝ] C) :
    C.map (shearEquiv hTop f : E →ₗ[ℝ] E) = C := by
  ext x; simp only [Submodule.mem_map]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
  · have : (shearEquiv hTop f : E →ₗ[ℝ] E) c = c := by
      simpa [shearEquiv] using congrArg (fun z : W₀ ↦ (f z : E))
        (Submodule.projectionOntoL_apply_right hTop ⟨c, hc⟩)
    rwa [← hcx, this]
  · simpa [shearEquiv] using congrArg (fun z : W₀ ↦ (f z : E))
      (Submodule.projectionOntoL_apply_right hTop ⟨x, hx⟩)

private theorem isClosed_and_rank_graphSubmodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E}
    (hC : IsCompl W₀.val C) (f : W₀.val →L[ℝ] C) :
    IsClosed (graphSubmodule f : Set E) ∧
      Module.rank ℝ (E ⧸ graphSubmodule f) = (k : Cardinal) := by
  have : FiniteDimensional ℝ C := (W₀.val.quotientEquivOfIsCompl C hC).finiteDimensional
  let hTop : W₀.val.IsTopCompl C := isTopCompl_of_isCompl_closed W₀.property.1 hC
  rw [← map_shearEquiv_eq_graphSubmodule hTop f]
  exact ⟨by
      rw [Submodule.map_coe]; exact
        (shearEquiv hTop f).toHomeomorph.isClosed_image.mpr W₀.property.1,
    rank_eq_nat_of_linearEquiv
      (Submodule.Quotient.equiv W₀.val _ (shearEquiv hTop f).toLinearEquiv rfl) W₀.property.2⟩

/-- Graph point in `CodimGrassmannian E k` built from `f : W₀.1 →L[ℝ] C`. -/
def graphPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ}
    (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E} (hC : IsCompl W₀.val C)
    (f : W₀.val →L[ℝ] C) : CodimGrassmannian E k :=
  ⟨graphSubmodule f, isClosed_and_rank_graphSubmodule W₀ hC f⟩

@[simp] theorem coe_graphPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ} (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E}
    (hC : IsCompl W₀.val C) (f : W₀.val →L[ℝ] C) : (graphPoint W₀ hC f).val = graphSubmodule f := by
      rfl

/-- Every graph point `graphPoint W₀ hC f` remains complementary to `C`. -/
theorem isCompl_graphPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℕ} (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E} (hC : IsCompl W₀.val C)
    (f : W₀.val →L[ℝ] C) : IsCompl (graphPoint W₀ hC f).val C := by
  have : FiniteDimensional ℝ C := (W₀.val.quotientEquivOfIsCompl C hC).finiteDimensional
  let hTop : W₀.val.IsTopCompl C := isTopCompl_of_isCompl_closed W₀.property.1 hC
  simpa [coe_graphPoint, map_shearEquiv_eq_graphSubmodule hTop f, map_compl_shearEquiv hTop f]
    using Submodule.isCompl_map (shearEquiv hTop f).toLinearEquiv hC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}

/-- Every subspace in `CodimGrassmannian H k` on a Hilbert space admits an orthogonal projection. -/
instance instHasOrthogonalProjectionVal (W : CodimGrassmannian H k) :
    W.val.HasOrthogonalProjection :=
  let _ : CompleteSpace W.val := W.property.1.completeSpace_coe; inferInstance

private theorem continuous_starProjection_graphPoint (W₀ : CodimGrassmannian H k)
    {C : Submodule ℝ H} (hC : IsCompl W₀.val C) :
    Continuous fun f : W₀.val →L[ℝ] C ↦ (graphPoint W₀ hC f).val.starProjection := by
  have : FiniteDimensional ℝ C := (W₀.val.quotientEquivOfIsCompl C hC).finiteDimensional
  have : CompleteSpace W₀.valᗮ := W₀.val.isClosed_orthogonal.completeSpace_coe
  have : FiniteDimensional ℝ W₀.valᗮ :=
    W₀.val.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  let hTop : W₀.val.IsTopCompl C := isTopCompl_of_isCompl_closed W₀.property.1 hC
  let B : (W₀.val →L[ℝ] C) → (W₀.valᗮ →L[ℝ] H) := fun f ↦
    adjoint (ContinuousLinearMap.id ℝ H - C.subtypeL ∘L f ∘L W₀.val.projectionOntoL C hTop) ∘L
      W₀.valᗮ.subtypeL
  have hB_cont : Continuous B := by fun_prop
  have hBadj_cont : Continuous fun f : W₀.val →L[ℝ] C ↦ adjoint (B f) := by fun_prop
  have hBB_cont := hBadj_cont.clm_comp hB_cont
  have hGram_inv (f : W₀.val →L[ℝ] C) : (adjoint (B f) ∘L B f).IsInvertible := by
    have hinj : Function.Injective (adjoint (B f) ∘L B f) :=
      (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
        have h0 : ⟪(adjoint (B f) ∘L B f) z, z⟫_ℝ = 0 := by rw [hz, inner_zero_left]
        rw [comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq] at h0
        have hBz : B f z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        have hB_eq : B f z = adjoint ((shearEquiv hTop f).symm : H →L[ℝ] H) (z : H) := rfl
        exact Subtype.ext ((shearEquiv hTop f).symm.adjoint_bijective.1
          ((hB_eq.symm.trans hBz).trans (map_zero _).symm))
    exact ⟨((adjoint (B f) ∘L B f : W₀.valᗮ →ₗ[ℝ] W₀.valᗮ).linearEquivOfInjective hinj
      rfl).toContinuousLinearEquiv, by ext; rfl⟩
  have hGram_cont : Continuous fun f : W₀.val →L[ℝ] C ↦ (adjoint (B f) ∘L B f).inverse :=
    continuous_iff_continuousAt.mpr fun f ↦
      ContinuousAt.comp_of_eq (continuousAt_inverse_endo (hGram_inv f)) hBB_cont.continuousAt rfl
  have hform (f : W₀.val →L[ℝ] C) : (graphPoint W₀ hC f).val.starProjection =
      ContinuousLinearMap.id ℝ H - B f ∘L (adjoint (B f) ∘L B f).inverse ∘L adjoint (B f) := by
    set Wf : Submodule ℝ H := (graphPoint W₀ hC f).val
    have horth_range : (B f).range = Wfᗮ := by
      ext y; have hWf : Wf = W₀.val.map (shearEquiv hTop f : H →ₗ[ℝ] H) :=
        (map_shearEquiv_eq_graphSubmodule hTop f).symm
      rw [hWf, LinearMap.mem_range, Submodule.mem_orthogonal]
      refine ⟨fun ⟨z, hz⟩ v hv ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv; rw [← hz]
        change ⟪(shearEquiv hTop f) u, adjoint ((shearEquiv hTop f).symm : H →L[ℝ] H) z.val⟫_ℝ = 0
        rw [adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
          (shearEquiv hTop f).symm_apply_apply]
        exact Submodule.inner_right_of_mem_orthogonal hu z.property
      · have hy' : adjoint (shearEquiv hTop f : H →L[ℝ] H) y ∈ W₀.valᗮ := fun u hu ↦ by
          rw [adjoint_inner_right]; exact hy _ (Submodule.mem_map_of_mem hu)
        refine ⟨⟨adjoint (shearEquiv hTop f : H →L[ℝ] H) y, hy'⟩, ?_⟩
        change (adjoint ((shearEquiv hTop f).symm : H →L[ℝ] H) ∘L
          adjoint (shearEquiv hTop f : H →L[ℝ] H)) y = y
        have hid : (shearEquiv hTop f : H →L[ℝ] H) ∘L ((shearEquiv hTop f).symm : H →L[ℝ] H) =
            ContinuousLinearMap.id ℝ H := by ext x; simp
        rw [← adjoint_comp, hid, adjoint_id, id_apply]
    have horth_proj : Wfᗮ.starProjection =
        B f ∘L (adjoint (B f) ∘L B f).inverse ∘L adjoint (B f) := by
      ext x; refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (by rw [← horth_range]; exact ⟨_, rfl⟩) fun w hw ↦ ?_
      obtain ⟨z, rfl⟩ : ∃ z, B f z = w := by simpa [← horth_range] using hw
      have hcancel : adjoint (B f) ((B f ∘L (adjoint (B f) ∘L B f).inverse ∘L adjoint (B f)) x) =
          adjoint (B f) x := by
        change (adjoint (B f) ∘L B f) ((adjoint (B f) ∘L B f).inverse (adjoint (B f) x)) = _
        exact (hGram_inv f).self_apply_inverse _
      rw [← adjoint_inner_left (B f), map_sub, hcancel, sub_self, inner_zero_left]
    have hsum : Wf.starProjection + Wfᗮ.starProjection = ContinuousLinearMap.id ℝ H :=
      ContinuousLinearMap.ext fun x ↦ by
        rw [add_apply, Submodule.starProjection_add_starProjection_orthogonal, id_apply]
    rw [horth_proj] at hsum; exact eq_sub_of_add_eq hsum
  rw [funext hform]; exact continuous_const.sub ((hB_cont.clm_comp hGram_cont).clm_comp hBadj_cont)

private theorem isCompl_iff_isInvertible_comp_starProjection (W : CodimGrassmannian H k)
    {C : Submodule ℝ H} [FiniteDimensional ℝ C] (hdim : Module.finrank ℝ C = k) :
    IsCompl W.val C ↔ (C.orthogonalProjectionOnto ∘L
      (ContinuousLinearMap.id ℝ H - W.val.starProjection) ∘L C.subtypeL).IsInvertible := by
  let S : C →L[ℝ] C :=
    C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - W.val.starProjection) ∘L C.subtypeL
  have hS_inner (c : C) : ⟪S c, c⟫_ℝ = ‖W.valᗮ.starProjection (c : H)‖ ^ 2 := by
    have h1 : ContinuousLinearMap.id ℝ H - W.val.starProjection = W.valᗮ.starProjection :=
      (Submodule.starProjection_orthogonal' W.val).symm
    have hidem : W.valᗮ.starProjection (W.valᗮ.starProjection (c : H)) =
        W.valᗮ.starProjection (c : H) :=
      Submodule.starProjection_eq_self_iff.mpr (W.valᗮ.starProjection_apply_mem (c : H))
    calc ⟪S c, c⟫_ℝ = ⟪C.starProjection (W.valᗮ.starProjection (c : H)), (c : H)⟫_ℝ := by
          simp [S, h1]
      _ = ⟪W.valᗮ.starProjection (c : H), (c : H)⟫_ℝ := by
        rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr c.property]
      _ = ‖W.valᗮ.starProjection (c : H)‖ ^ 2 := by
        rw [← hidem, Submodule.inner_starProjection_left_eq_right, hidem,
          real_inner_self_eq_norm_sq]
  rw [isCompl_iff_disjoint_of_finrank_eq (hdim.trans W.finrank_quotient.symm)]
  refine ⟨fun hdisj ↦ ?_, fun hInv ↦ Submodule.disjoint_def.mpr fun x hxW hxC ↦ ?_⟩
  · have hinj : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun c hc ↦ by
      have h0 : ‖W.valᗮ.starProjection (c : H)‖ ^ 2 = 0 := by rw [← hS_inner c, hc, inner_zero_left]
      have hcW : (c : H) ∈ W.val := by
        have := (Submodule.starProjection_apply_eq_zero_iff W.valᗮ).mp
          (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        rwa [Submodule.orthogonal_orthogonal] at this
      exact Subtype.ext (hdisj.le_bot ⟨hcW, c.property⟩)
    exact ⟨((S : C →ₗ[ℝ] C).linearEquivOfInjective hinj rfl).toContinuousLinearEquiv, by ext; rfl⟩
  · have hSx : S ⟨x, hxC⟩ = 0 := by simp [S, Submodule.starProjection_eq_self_iff.mpr hxW]
    exact congrArg Subtype.val (hInv.injective (hSx.trans (map_zero S).symm))

private def recoverGraphOp (W₀ : CodimGrassmannian H k) {C : Submodule ℝ H}
    [C.HasOrthogonalProjection] (P : H →L[ℝ] H) : W₀.val →L[ℝ] C :=
  -((C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L C.subtypeL).inverse ∘L
    C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L W₀.val.subtypeL)

omit [CompleteSpace H] in
private theorem continuousAt_recoverGraphOp (W₀ : CodimGrassmannian H k) {C : Submodule ℝ H}
    [FiniteDimensional ℝ C] [C.HasOrthogonalProjection] {P : H →L[ℝ] H}
    (hInv : (C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L
      C.subtypeL).IsInvertible) : ContinuousAt (recoverGraphOp W₀ (C := C)) P := by
  have : CompleteSpace C := FiniteDimensional.completeSpace ℝ C
  have hS : Continuous fun Q : H →L[ℝ] H ↦
      C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - Q) ∘L C.subtypeL := by fun_prop
  have hT : Continuous fun Q : H →L[ℝ] H ↦
      C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - Q) ∘L W₀.val.subtypeL := by
        fun_prop
  exact (((ContinuousAt.comp_of_eq (continuousAt_inverse_endo hInv) hS.continuousAt rfl).clm_comp
    hT.continuousAt).neg).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem recoverGraphOp_starProjection_eq (W₀ : CodimGrassmannian H k) {C : Submodule ℝ H}
    (hC : IsCompl W₀.val C) [FiniteDimensional ℝ C] [C.HasOrthogonalProjection]
    (hdim : Module.finrank ℝ C = k) (f : W₀.val →L[ℝ] C) :
    recoverGraphOp W₀ (C := C) (graphPoint W₀ hC f).val.starProjection = f := by
  set P := (graphPoint W₀ hC f).val.starProjection
  set S := C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L C.subtypeL
  have hInvS := (isCompl_iff_isInvertible_comp_starProjection (graphPoint W₀ hC f) hdim).mp
    (isCompl_graphPoint W₀ hC f)
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hmem : (u : H) + (f u : H) ∈ (graphPoint W₀ hC f).val := ⟨u, rfl⟩
  have hkill : (ContinuousLinearMap.id ℝ H - P) ((u : H) + (f u : H)) = 0 := by
    simp only [id_apply, sub_apply, P, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hSf : S (f u) =
      -(C.orthogonalProjectionOnto ((ContinuousLinearMap.id ℝ H - P) (u : H))) := by
    have := congrArg C.orthogonalProjectionOnto hkill
    rw [map_add, map_add, map_zero] at this; exact eq_neg_of_add_eq_zero_right this
  have hdef : recoverGraphOp W₀ (C := C) P u =
      -(S.inverse (C.orthogonalProjectionOnto ((ContinuousLinearMap.id ℝ H - P) (u : H)))) := rfl
  rw [hdef, ← map_neg S.inverse, ← hSf, hInvS.inverse_apply_self]

end HilbertCharts

section CanonicalTopology
open ContinuousLinearMap
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E] {k : ℕ}

/-- Every model-mapped subspace in `HilbertableModel ℝ E` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionModelMap (W : CodimGrassmannian E k) :
    (W.val.map
      (IsHilbertable.modelEquiv ℝ E : E →ₗ[ℝ] HilbertableModel ℝ E)).HasOrthogonalProjection :=
  instHasOrthogonalProjectionVal (mapEquiv (IsHilbertable.modelEquiv ℝ E) W)

/-- Topological space structure on `CodimGrassmannian E k`, induced by orthogonal projection in
`HilbertableModel ℝ E` along `IsHilbertable.modelEquiv ℝ E`. -/
instance instTopologicalSpace : TopologicalSpace (CodimGrassmannian E k) :=
  TopologicalSpace.induced (fun W : CodimGrassmannian E k ↦
    (W.val.map (IsHilbertable.modelEquiv ℝ E : E →ₗ[ℝ] HilbertableModel ℝ E)).starProjection)
    inferInstance

private theorem isCompl_map_iff {A : Type*} {B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (e : A ≃ₗ[ℝ] B) (W C : Submodule ℝ A) :
    IsCompl (W.map (e : A →ₗ[ℝ] B)) (C.map (e : A →ₗ[ℝ] B)) ↔ IsCompl W C :=
  ⟨fun h ↦ by
    have hm := Submodule.isCompl_map e.symm h
    have hW : (W.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A) = W := by ext x; simp
    have hC : (C.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A) = C := by ext x; simp
    rwa [hW, hC] at hm, fun h ↦ Submodule.isCompl_map e h⟩

/-- For any `W₀ : CodimGrassmannian E k` and any complement `C` of `W₀.1` (`IsCompl W₀.1 C`), the
chart domain `{W : CodimGrassmannian E k | IsCompl W.1 C}` is open in `CodimGrassmannian E k`. -/
theorem isOpen_setOf_isCompl (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E}
    (hC : IsCompl W₀.val C) : IsOpen {W : CodimGrassmannian E k | IsCompl W.val C} := by
  let e := IsHilbertable.modelEquiv ℝ E
  let C' : Submodule ℝ (HilbertableModel ℝ E) := C.map (e : E →ₗ[ℝ] _)
  have hC' : IsCompl (mapEquiv e W₀).val C' := Submodule.isCompl_map e.toLinearEquiv hC
  have : FiniteDimensional ℝ C' :=
    ((mapEquiv e W₀).val.quotientEquivOfIsCompl C' hC').finiteDimensional
  have hdimC' : Module.finrank ℝ C' = k := by
    rw [← ((mapEquiv e W₀).val.quotientEquivOfIsCompl C' hC').finrank_eq,
      (mapEquiv e W₀).finrank_quotient]
  have : CompleteSpace C' := FiniteDimensional.completeSpace ℝ C'
  let S_op : (HilbertableModel ℝ E →L[ℝ] HilbertableModel ℝ E) → (C' →L[ℝ] C') := fun P ↦
    C'.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ _ - P) ∘L C'.subtypeL
  have hS_cont : Continuous S_op := by fun_prop
  rw [isOpen_induced_iff]
  refine ⟨S_op ⁻¹' {L : C' →L[ℝ] C' | L.IsInvertible},
    isOpen_setOfPred_isInvertible.preimage hS_cont, ?_⟩
  ext W; exact (isCompl_iff_isInvertible_comp_starProjection (mapEquiv e W) hdimC').symm.trans
    (isCompl_map_iff e.toLinearEquiv W.val C)

private def conjGraphEquiv {A : Type u} {B : Type v}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (φ : A ≃L[ℝ] B) (W₀ : CodimGrassmannian A k) (C : Submodule ℝ A) :
    (W₀.val →L[ℝ] C) ≃L[ℝ] ((mapEquiv φ W₀).val →L[ℝ] C.map (φ : A →ₗ[ℝ] B)) :=
  let eW := ContinuousLinearEquiv.submoduleMap φ W₀.val
  let eC := ContinuousLinearEquiv.submoduleMap φ C
  { toFun := fun f ↦ eC.toContinuousLinearMap ∘L f ∘L eW.symm.toContinuousLinearMap
    invFun := fun g ↦ eC.symm.toContinuousLinearMap ∘L g ∘L eW.toContinuousLinearMap
    left_inv := fun f ↦ by
      ext1 u; change eC.symm (eC (f (eW.symm (eW u)))) = f u
      rw [eW.symm_apply_apply, eC.symm_apply_apply]
    right_inv := fun g ↦ by
      ext1 u'; change eC (eC.symm (g (eW (eW.symm u')))) = g u'
      have hu : eW (eW.symm u') = u' := eW.apply_symm_apply u'; rw [hu, eC.apply_symm_apply]
    map_add' := fun _ _ ↦ by ext1; exact map_add eC _ _
    map_smul' := fun c _ ↦ by ext1; exact map_smul eC c _
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private theorem mapEquiv_graphPoint {A : Type u} {B : Type v}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (φ : A ≃L[ℝ] B) (W₀ : CodimGrassmannian A k) {C : Submodule ℝ A} (hC : IsCompl W₀.val C)
    (f : W₀.val →L[ℝ] C) : mapEquiv φ (graphPoint W₀ hC f) =
      graphPoint (mapEquiv φ W₀) (Submodule.isCompl_map φ.toLinearEquiv hC)
        (conjGraphEquiv φ W₀ C f) := by
  let eW := ContinuousLinearEquiv.submoduleMap φ W₀.val
  ext y; simp only [coe_mapEquiv_apply, coe_graphPoint, Submodule.mem_map, mem_graphSubmodule_iff]
  refine ⟨fun ⟨x, ⟨u, hux⟩, hxy⟩ ↦ ⟨eW u, ?_⟩, fun ⟨u', hu'⟩ ↦ ?_⟩
  · have hux' : (u : A) + (f u : A) = x := hux; rw [← hxy, ← hux', map_add]
    change (eW u : B) + ((conjGraphEquiv φ W₀ C f) (eW u) : B) = φ u + φ (f u)
    have h2 : (((conjGraphEquiv φ W₀ C f) (eW u) : C.map (φ : A →ₗ[ℝ] B)) : B) = φ (f u : A) := by
      change φ (f (eW.symm (eW u)) : A) = φ (f u : A); rw [eW.symm_apply_apply]
    rw [h2]; rfl
  · have hu'' : (u' : B) + ((conjGraphEquiv φ W₀ C f) u' : B) = y := hu'
    refine ⟨(eW.symm u' : A) + (f (eW.symm u') : A), ⟨eW.symm u', rfl⟩, ?_⟩
    rw [map_add, ← hu'']; congr 1; exact congrArg Subtype.val (eW.apply_symm_apply u')

variable [CompleteSpace E]

/-- **Banach graph chart homeomorphism** on `CodimGrassmannian E k`: sending `f : W₀.1 →L[ℝ] C` to
`graphSubmodule f = (W₀.1.subtypeL + C.subtypeL ∘L f).range` is a homeomorphism onto
`{W : CodimGrassmannian E k | IsCompl W.1 C}`. -/
def graphChart (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E} (hC : IsCompl W₀.val C) :
    (W₀.val →L[ℝ] C) ≃ₜ {W : CodimGrassmannian E k | IsCompl W.val C} := by
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let W₀' : CodimGrassmannian M k := mapEquiv e W₀
  let C' : Submodule ℝ M := C.map (e : E →ₗ[ℝ] M)
  have hC' : IsCompl W₀'.val C' := Submodule.isCompl_map e.toLinearEquiv hC
  have : FiniteDimensional ℝ C := (W₀.val.quotientEquivOfIsCompl C hC).finiteDimensional
  have : FiniteDimensional ℝ C' := (W₀'.val.quotientEquivOfIsCompl C' hC').finiteDimensional
  have : CompleteSpace C' := FiniteDimensional.completeSpace ℝ C'
  have hdimC' : Module.finrank ℝ C' = k := by
    rw [← (W₀'.val.quotientEquivOfIsCompl C' hC').finrank_eq, W₀'.finrank_quotient]
  let conj := conjGraphEquiv e W₀ C
  let toFun : (W₀.val →L[ℝ] C) → {W : CodimGrassmannian E k | IsCompl W.val C} :=
    fun f ↦ ⟨graphPoint W₀ hC f, isCompl_graphPoint W₀ hC f⟩
  let invFun : {W : CodimGrassmannian E k | IsCompl W.val C} → (W₀.val →L[ℝ] C) :=
    fun W ↦ conj.symm (recoverGraphOp W₀' (C := C') (mapEquiv e W.val).val.starProjection)
  have hleft (f : W₀.val →L[ℝ] C) : invFun (toFun f) = f := by
    dsimp only [invFun, toFun]
    rw [mapEquiv_graphPoint e W₀ hC f, recoverGraphOp_starProjection_eq W₀' hC' hdimC' (conj f),
      conj.symm_apply_apply]
  have hright (W : {W : CodimGrassmannian E k | IsCompl W.val C}) : toFun (invFun W) = W := by
    have hWTop : W.val.val.IsTopCompl C := isTopCompl_of_isCompl_closed W.val.property.1 W.property
    let f₀ : W₀.val →L[ℝ] C := -(C.projectionOntoL W.val.val hWTop.symm ∘L W₀.val.subtypeL)
    have hgf₀ : graphPoint W₀ hC f₀ = W.val := ext <| eq_of_le_of_isCompl
      (by rintro _ ⟨u, rfl⟩
          have hdecomp := Submodule.projectionL_add_projectionL_eq_self hWTop (u : E)
          have hf₀u : (f₀ u : E) = -(C.projectionL W.val.val hWTop.symm (u : E)) := rfl
          have hsub : (u : E) + (f₀ u : E) = W.val.val.projectionL C hWTop (u : E) := by
            rw [hf₀u, ← sub_eq_add_neg]; symm; rw [eq_sub_iff_add_eq]; exact hdecomp
          change (u : E) + (f₀ u : E) ∈ W.val.val; rw [hsub]
          exact Submodule.projectionL_apply_mem hWTop _)
      (isCompl_graphPoint W₀ hC f₀) W.property
    have hto : toFun f₀ = W := Subtype.ext hgf₀; rw [← hto, hleft f₀]
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
    have hcomp : ((fun W : CodimGrassmannian E k ↦ (W.val.map (e : E →ₗ[ℝ] M)).starProjection) ∘
        fun f ↦ graphPoint W₀ hC f) =
        (fun g : W₀'.val →L[ℝ] C' ↦ (graphPoint W₀' hC' g).val.starProjection) ∘ conj := by
      funext f; change (mapEquiv e (graphPoint W₀ hC f)).val.starProjection =
        (graphPoint W₀' hC' (conj f)).val.starProjection
      rw [mapEquiv_graphPoint e W₀ hC f]
    rw [hcomp]; exact (continuous_starProjection_graphPoint W₀' hC').comp conj.continuous
  have hcont_inv : Continuous invFun := by
    refine conj.symm.continuous.comp (continuous_iff_continuousAt.mpr fun W ↦ ?_)
    have hproj_dom : Continuous (fun X : CodimGrassmannian E k ↦
        (X.val.map (e : E →ₗ[ℝ] M)).starProjection) := continuous_induced_dom
    have hP_cont : Continuous fun W' : {W : CodimGrassmannian E k | IsCompl W.val C} ↦
        ((W'.val.val.map (e : E →ₗ[ℝ] M)).starProjection) := hproj_dom.comp continuous_subtypeVal
    have hInvS := (isCompl_iff_isInvertible_comp_starProjection (mapEquiv e W.val) hdimC').mp
      (Submodule.isCompl_map e.toLinearEquiv W.property)
    exact ContinuousAt.comp (g := recoverGraphOp W₀' (C := C'))
      (continuousAt_recoverGraphOp W₀' hInvS) hP_cont.continuousAt
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩

@[simp] theorem coe_graphChart_apply (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E}
    (hC : IsCompl W₀.val C) (f : W₀.val →L[ℝ] C) :
    ((graphChart W₀ hC f : CodimGrassmannian E k).val) = graphSubmodule f := by rfl

@[simp] theorem graphChart_zero (W₀ : CodimGrassmannian E k) {C : Submodule ℝ E}
    (hC : IsCompl W₀.val C) : (graphChart W₀ hC 0 : CodimGrassmannian E k) = W₀ := by ext x; simp

private theorem continuous_mapEquiv {A : Type u} {B : Type v}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [IsHilbertable ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [IsHilbertable ℝ B]
    (φ : A ≃L[ℝ] B) : Continuous (mapEquiv (k := k) φ) := by
  refine continuous_iff_continuousAt.mpr fun W₀ ↦ ?_
  obtain ⟨C, hTop⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional_quotient W₀.property.1).exists_isTopCompl
  have hC : IsCompl W₀.val C := hTop.isCompl
  have hC' : IsCompl (mapEquiv φ W₀).val (C.map (φ : A →ₗ[ℝ] B)) :=
    Submodule.isCompl_map φ.toLinearEquiv hC
  let U : Set (CodimGrassmannian A k) := {W | IsCompl W.val C}
  let conj := conjGraphEquiv φ W₀ C
  let localMap : U → CodimGrassmannian B k :=
    fun W ↦ (graphChart (mapEquiv φ W₀) hC' (conj ((graphChart W₀ hC).symm W))).val
  have hagree : U.domRestrict (mapEquiv φ) = localMap := by
    funext W; obtain ⟨f, rfl⟩ := (graphChart W₀ hC).surjective W
    dsimp only [Set.domRestrict_apply, localMap]; rw [(graphChart W₀ hC).symm_apply_apply]; ext y
    rw [coe_graphChart_apply, ← coe_graphPoint _ hC', ← mapEquiv_graphPoint φ W₀ hC f,
      coe_mapEquiv_apply, coe_mapEquiv_apply, coe_graphChart_apply, coe_graphPoint]
  have hcontOn : ContinuousOn (mapEquiv φ) U := by
    rw [continuousOn_iff_continuous_domRestrict, hagree]
    exact continuous_subtypeVal.comp ((graphChart (mapEquiv φ W₀) hC').continuous.comp
      (conj.continuous.comp (graphChart W₀ hC).symm.continuous))
  exact hcontOn.continuousAt ((isOpen_setOf_isCompl W₀ hC).mem_nhds hC)

/-- Every `e : E ≃L[ℝ] F` between real Hilbertable Banach spaces induces a homeomorphism
`CodimGrassmannian E k ≃ₜ CodimGrassmannian F k`. -/
def mapHomeomorph {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [IsHilbertable ℝ F] (e : E ≃L[ℝ] F) : CodimGrassmannian E k ≃ₜ CodimGrassmannian F k :=
  ⟨mapEquiv e, continuous_mapEquiv e, continuous_mapEquiv e.symm⟩

@[simp] theorem coe_mapHomeomorph_apply {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [IsHilbertable ℝ F] (e : E ≃L[ℝ] F) (W : CodimGrassmannian E k) :
    (mapHomeomorph e W).val = W.val.map (e : E →ₗ[ℝ] F) := by rfl

@[simp] theorem mapHomeomorph_symm {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [IsHilbertable ℝ F] (e : E ≃L[ℝ] F) :
    (mapHomeomorph (k := k) e).symm = mapHomeomorph e.symm := by ext W x; rfl

end CanonicalTopology

section HilbertDuality
open ContinuousLinearMap
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}

/-- On any real Hilbert space `H`, `W ↦ W.1.starProjection` is a topological embedding. -/
theorem isEmbedding_starProjection :
    Topology.IsEmbedding (fun W : CodimGrassmannian H k ↦ W.val.starProjection) := by
  have hinj : Function.Injective (fun W : CodimGrassmannian H k ↦ W.val.starProjection) :=
    fun W₁ W₂ h ↦ ext <| by
      dsimp only at h
      rw [← Submodule.range_starProjection W₁.val, ← Submodule.range_starProjection W₂.val, h]
  refine ⟨⟨le_antisymm ?_ ?_⟩, hinj⟩
  · rw [← continuous_iff_le_induced]; refine continuous_iff_continuousAt.mpr fun W₀ ↦ ?_
    obtain ⟨C, hTop⟩ :=
      (Submodule.ClosedComplemented.of_finiteDimensional_quotient W₀.property.1).exists_isTopCompl
    have hC : IsCompl W₀.val C := hTop.isCompl
    let U : Set (CodimGrassmannian H k) := {W | IsCompl W.val C}
    let localProj : U → (H →L[ℝ] H) :=
      fun W ↦ (graphPoint W₀ hC ((graphChart W₀ hC).symm W)).val.starProjection
    have hagree : U.domRestrict (fun W : CodimGrassmannian H k ↦ W.val.starProjection) =
      localProj :=
      funext fun W ↦ by
        dsimp only [Set.domRestrict_apply, localProj]
        have hW : W.val = graphPoint W₀ hC ((graphChart W₀ hC).symm W) := ext <| by
          rw [coe_graphPoint, ← coe_graphChart_apply W₀ hC]
          exact (congrArg (fun Z : CodimGrassmannian H k ↦ Z.val)
            (congrArg Subtype.val ((graphChart W₀ hC).apply_symm_apply W))).symm
        exact congrArg (fun X : CodimGrassmannian H k ↦ X.val.starProjection) hW
    have hcontOn : ContinuousOn (fun W : CodimGrassmannian H k ↦ W.val.starProjection) U := by
      rw [continuousOn_iff_continuous_domRestrict, hagree]
      exact (continuous_starProjection_graphPoint W₀ hC).comp (graphChart W₀ hC).symm.continuous
    exact hcontOn.continuousAt ((isOpen_setOf_isCompl W₀ hC).mem_nhds hC)
  · intro V hV
    refine @isOpen_iff_forall_mem_open (CodimGrassmannian H k)
      (TopologicalSpace.induced (fun W : CodimGrassmannian H k ↦
        W.val.starProjection) inferInstance)
      V |>.mpr fun W₀ hW₀ ↦ ?_
    obtain ⟨C, hTop⟩ :=
      (Submodule.ClosedComplemented.of_finiteDimensional_quotient W₀.property.1).exists_isTopCompl
    have hC : IsCompl W₀.val C := hTop.isCompl
    have : FiniteDimensional ℝ C := (W₀.val.quotientEquivOfIsCompl C hC).finiteDimensional
    have hdimC : Module.finrank ℝ C = k := by
      rw [← (W₀.val.quotientEquivOfIsCompl C hC).finrank_eq, W₀.finrank_quotient]
    have : CompleteSpace C := FiniteDimensional.completeSpace ℝ C
    let S_op : (H →L[ℝ] H) → (C →L[ℝ] C) := fun P ↦
      C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L C.subtypeL
    have hS_cont : Continuous S_op := by fun_prop
    have hInv₀ := (isCompl_iff_isInvertible_comp_starProjection W₀ hdimC).mp hC
    let Φ : (H →L[ℝ] H) → CodimGrassmannian H k :=
      fun P ↦ (graphChart W₀ hC (recoverGraphOp W₀ (C := C) P)).val
    have hΦ₀ : Φ W₀.val.starProjection = W₀ := by
      have hW₀_gp : graphPoint W₀ hC 0 = W₀ := by ext x; simp
      have hrec0 : recoverGraphOp W₀ (C := C) W₀.val.starProjection = 0 := by
        simpa [hW₀_gp] using recoverGraphOp_starProjection_eq W₀ hC hdimC (0 : W₀.val →L[ℝ] C)
      dsimp only [Φ]; rw [hrec0]; exact graphChart_zero W₀ hC
    have hgc : Continuous (fun f : W₀.val →L[ℝ] C ↦ (graphChart W₀ hC f).val) :=
      continuous_subtypeVal.comp (graphChart W₀ hC).continuous
    have hΦ_at : ContinuousAt Φ W₀.val.starProjection :=
      ContinuousAt.comp (g := fun f : W₀.val →L[ℝ] C ↦ (graphChart W₀ hC f).val)
        hgc.continuousAt (continuousAt_recoverGraphOp W₀ hInv₀)
    obtain ⟨Ω₁, hΩ₁_sub, hΩ₁_open, hP₀_Ω₁⟩ :=
      mem_nhds_iff.mp (hΦ_at.preimage_mem_nhds (hV.mem_nhds (hΦ₀.symm ▸ hW₀)))
    refine ⟨(fun W : CodimGrassmannian H k ↦ W.val.starProjection) ⁻¹'
      (Ω₁ ∩ S_op ⁻¹' {L : C →L[ℝ] C | L.IsInvertible}), ?_,
      isOpen_induced (hΩ₁_open.inter (isOpen_setOfPred_isInvertible.preimage hS_cont)),
      ⟨hP₀_Ω₁, hInv₀⟩⟩
    rintro W ⟨hW₁, hW₂⟩
    obtain ⟨f, hf⟩ := (graphChart W₀ hC).surjective
      ⟨W, (isCompl_iff_isInvertible_comp_starProjection W hdimC).mpr hW₂⟩
    have hW_gp : W = graphPoint W₀ hC f := by
      ext x; simpa [coe_graphChart_apply] using SetLike.ext_iff.mp
        (congrArg (fun Z : CodimGrassmannian H k ↦ Z.val) (congrArg Subtype.val hf)).symm x
    have hrecf : recoverGraphOp W₀ (C := C) W.val.starProjection = f := by
      rw [hW_gp]; exact recoverGraphOp_starProjection_eq W₀ hC hdimC f
    have hΦW : Φ W.val.starProjection = W := by
      dsimp only [Φ]; rw [hrecf]; exact congrArg Subtype.val hf
    exact hΦW ▸ hΩ₁_sub hW₁

variable (H k) in
/-- Orthogonal complement duality `W ↦ W.1ᗮ` is a homeomorphism `CodimGrassmannian H k ≃ₜ
DimGrassmannian H k` for any real Hilbert space `H`. -/
def orthogonalHomeomorph : CodimGrassmannian H k ≃ₜ DimGrassmannian H k := by
  let toFun : CodimGrassmannian H k → DimGrassmannian H k := fun W ↦
    ⟨Submodule.orthogonal W.val,
      W.val.quotientEquivOrthogonal.toLinearEquiv.rank_eq.symm.trans W.property.2⟩
  let invFun : DimGrassmannian H k → CodimGrassmannian H k := fun U ↦
    ⟨Submodule.orthogonal U.val, U.val.isClosed_orthogonal, by
      have : CompleteSpace (Submodule.orthogonal U.val) :=
        U.val.isClosed_orthogonal.completeSpace_coe
      exact ((Submodule.orthogonal U.val).quotientEquivOrthogonal.toLinearEquiv.trans
        (LinearEquiv.ofEq _ _ (Submodule.orthogonal_orthogonal (K :=
          U.val)))).rank_eq.trans U.property⟩
  have hcont_to : Continuous toFun := by
    rw [DimGrassmannian.isEmbedding_starProjection.continuous_iff]
    have heq : ((fun U : DimGrassmannian H k ↦ U.val.starProjection) ∘ toFun) =
        fun W : CodimGrassmannian H k ↦ ContinuousLinearMap.id ℝ H - W.val.starProjection :=
      funext fun W ↦ Submodule.starProjection_orthogonal' W.val
    rw [heq]; exact continuous_const.sub isEmbedding_starProjection.continuous
  have hcont_inv : Continuous invFun := by
    rw [isEmbedding_starProjection.continuous_iff]
    have heq : ((fun W : CodimGrassmannian H k ↦ W.val.starProjection) ∘ invFun) =
        fun U : DimGrassmannian H k ↦ ContinuousLinearMap.id ℝ H - U.val.starProjection :=
      funext fun U ↦ Submodule.starProjection_orthogonal' U.val
    rw [heq]; exact continuous_const.sub DimGrassmannian.isEmbedding_starProjection.continuous
  exact ⟨⟨toFun, invFun,
    fun W ↦ ext (Submodule.orthogonal_orthogonal (K := W.val)),
    fun U ↦ DimGrassmannian.ext (Submodule.orthogonal_orthogonal (K := U.val))⟩,
    hcont_to, hcont_inv⟩

@[simp] theorem coe_orthogonalHomeomorph_apply (W : CodimGrassmannian H k) :
    (orthogonalHomeomorph H k W).val = W.valᗮ := by rfl

@[simp] theorem coe_orthogonalHomeomorph_symm_apply (U : DimGrassmannian H k) :
    ((orthogonalHomeomorph H k).symm U).val = U.valᗮ := by rfl

end HilbertDuality
end CodimGrassmannian
end SpectralFlow
end
