/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Locally Convex Injective Tensor Products and the Comparison Map `⊗_π → ⊗_ε`

This module defines the locally convex injective tensor product
`LocallyConvex.InjectiveTensorProduct 𝕜 E F` and its separated uniform completion
`LocallyConvex.CompletedInjectiveTensorProduct 𝕜 E F`, establishes their Hausdorff (`T2Space`) and
`SeparatingDual` properties when the factors have separating continuous duals, constructs the
canonical continuous comparison maps `E ⊗_π F →L[𝕜] E ⊗_ε F` and `E ⊗̂_π F →L[𝕜] E ⊗̂_ε F`,
proves that the uncompleted comparison map is a topological isomorphism if and only if the
completed comparison map is, and derives the forward direction of Grothendieck's `π = ε`
topological isomorphism for nuclear spaces.

## Main declarations

- `LocallyConvex.InjectiveTensorProduct`, `InjectiveTensorProduct.equiv`,
  `InjectiveTensorProduct.tmul`, `InjectiveTensorProduct.seminorm`,
  `InjectiveTensorProduct.withSeminorms`, `InjectiveTensorProduct.map`,
  `InjectiveTensorProduct.commCLM`: locally convex injective tensor product and its functorial API.
- `WithSeminorms.injectiveTensorProduct`, `WithSeminorms.injectiveTensorProduct_finsetSup`,
  `WithSeminorms.injectiveTensorProduct_monotone`: generating cross-seminorm criteria for `⊗_ε`.
- `LocallyConvex.CompletedInjectiveTensorProduct`, `CompletedInjectiveTensorProduct.tmul`,
  `CompletedInjectiveTensorProduct.seminorm`, `CompletedInjectiveTensorProduct.map`,
  `WithSeminorms.completedInjectiveTensorProduct`: separated uniform completion `E ⊗̂_ε F`.
- `LocallyConvex.InjectiveTensorProduct.instSeparatingDual`,
  `LocallyConvex.InjectiveTensorProduct.instT2Space`,
  `LocallyConvex.ProjectiveTensor.instSeparatingDualOfSeparatingDual`,
  `LocallyConvex.ProjectiveTensor.instT2SpaceOfSeparatingDual`:
  Hausdorff and separating-dual permanence for both topological tensor products.
- `LocallyConvex.ProjectiveTensor.toInjectiveTensorProduct`,
  `LocallyConvex.CompletedProjectiveTensor.toCompletedInjectiveTensorProduct`,
  `LocallyConvex.isHomeomorph_toInjectiveTensor_iff_completed`: the canonical continuous linear
  bijection `E ⊗_π F → E ⊗_ε F`, its completion, and the equivalence of their homeomorphism
  properties on Hausdorff factors.
- `IsNuclearSpace.projectiveToInjectiveCLE`,
  `IsNuclearSpace.completedProjectiveToInjectiveCLE`: Grothendieck's topological isomorphisms
  `E ⊗_π F ≃L[𝕜] E ⊗_ε F` and `E ⊗̂_π F ≃L[𝕜] E ⊗̂_ε F` for a nuclear space `E`.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

/-! ### Auxiliary lemmas for `Seminorm.injectiveTensor` -/

namespace Seminorm

section InjectiveSeminormHelpers

variable {𝕜 E F E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]

/-- Upper bound on a pure tensor for `Seminorm.injectiveTensor`. -/
theorem injectiveTensor_apply_tmul_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    (p.injectiveTensor q) (x ⊗ₜ[𝕜] y) ≤ p x * q y :=
  (p.injectiveTensor_le_projectiveTensor q (x ⊗ₜ[𝕜] y)).trans (p.projectiveTensor_tmul_le q x y)

/-- Functorial bound for `Seminorm.injectiveTensor` under seminorm-bounded linear maps. -/
theorem injectiveTensor_apply_map_le {p₁ : Seminorm 𝕜 E₁} {p₂ : Seminorm 𝕜 E₂}
    {q₁ : Seminorm 𝕜 F₁} {q₂ : Seminorm 𝕜 F₂}
    {f : E₁ →ₗ[𝕜] E₂} {g : F₁ →ₗ[𝕜] F₂} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ x, p₂ (f x) ≤ C₁ * p₁ x) (hg : ∀ y, q₂ (g y) ≤ C₂ * q₁ y)
    (z : E₁ ⊗[𝕜] F₁) :
    (p₂.injectiveTensor q₂) (TensorProduct.map f g z) ≤
      (C₁ * C₂) * (p₁.injectiveTensor q₁) z := by
  let f' : p₁.Pre →L[𝕜] p₂.Pre :=
    (p₂.toPre.toLinearMap.comp (f.comp p₁.ofPre.toLinearMap)).mkContinuous C₁ fun x ↦ by
      simpa [norm_toPre, ofPre_apply, Pre.norm_def] using hf x.toCarrier
  let g' : q₁.Pre →L[𝕜] q₂.Pre :=
    (q₂.toPre.toLinearMap.comp (g.comp q₁.ofPre.toLinearMap)).mkContinuous C₂ fun y ↦ by
      simpa [norm_toPre, ofPre_apply, Pre.norm_def] using hg y.toCarrier
  have hfg : TensorProduct.congr p₂.toPre q₂.toPre (TensorProduct.map f g z) =
      TensorProduct.map f'.toLinearMap g'.toLinearMap
        (TensorProduct.congr p₁.toPre q₁.toPre z) := by
    induction z with
    | tmul x y => simp [f', g']
    | add u v hu hv => simp [hu, hv]
  have hf'_norm : ‖f'‖ ≤ C₁ := LinearMap.mkContinuous_norm_le _ hC₁ _
  have hg'_norm : ‖g'‖ ≤ C₂ := LinearMap.mkContinuous_norm_le _ hC₂ _
  calc (p₂.injectiveTensor q₂) (TensorProduct.map f g z)
      = TensorProduct.injectiveSeminorm 𝕜 p₂.Pre q₂.Pre
          (TensorProduct.map f'.toLinearMap g'.toLinearMap
            (TensorProduct.congr p₁.toPre q₁.toPre z)) := by
          rw [injectiveTensor_def, hfg]
    _ ≤ ‖f'‖ * ‖g'‖ * (p₁.injectiveTensor q₁) z :=
          TensorProduct.injectiveSeminorm_map_le f' g' _
    _ ≤ (C₁ * C₂) * (p₁.injectiveTensor q₁) z := by gcongr

/-- Scalar domination for `Seminorm.injectiveTensor`. -/
theorem injectiveTensor_le_mul_smul {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    {C₁ C₂ : ℝ≥0} (hp : p₁ ≤ C₁ • p₂) (hq : q₁ ≤ C₂ • q₂) :
    p₁.injectiveTensor q₁ ≤ (C₁ * C₂) • (p₂.injectiveTensor q₂) := fun z ↦ by
  have h := injectiveTensor_apply_map_le (p₁ := p₂) (p₂ := p₁) (q₁ := q₂) (q₂ := q₁)
    (f := LinearMap.id) (g := LinearMap.id) (C₁ := C₁) (C₂ := C₂)
    C₁.coe_nonneg C₂.coe_nonneg hp hq z
  simpa only [TensorProduct.map_id, LinearMap.id_apply, smul_apply, NNReal.smul_def,
    NNReal.coe_mul, smul_eq_mul] using h

end InjectiveSeminormHelpers

section InjectiveSeminormRCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Symmetry of `Seminorm.injectiveTensor` over `[RCLike 𝕜]`. -/
theorem injectiveTensor_apply_comm
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    (q.injectiveTensor p) (TensorProduct.comm 𝕜 E F z) = (p.injectiveTensor q) z := by
  have hcomm : TensorProduct.congr q.toPre p.toPre (TensorProduct.comm 𝕜 E F z) =
      TensorProduct.comm 𝕜 p.Pre q.Pre (TensorProduct.congr p.toPre q.toPre z) := by
    induction z with
    | tmul x y => simp
    | add u v hu hv => simp [hu, hv]
  rw [injectiveTensor_def, injectiveTensor_def, hcomm, TensorProduct.injectiveSeminorm_comm]

/-- Evaluation bound for a rank-one bilinear pairing `φ ⊗ ψ` against `Seminorm.injectiveTensor`. -/
theorem norm_lift_mul_le_injectiveTensor
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    {φ : E →ₗ[𝕜] 𝕜} {ψ : F →ₗ[𝕜] 𝕜} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hφ : ∀ x, ‖φ x‖ ≤ C₁ * p x) (hψ : ∀ y, ‖ψ y‖ ≤ C₂ * q y) (z : E ⊗[𝕜] F) :
    ‖TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ φ ψ) z‖ ≤
      (C₁ * C₂) * (p.injectiveTensor q) z := by
  let φ' : StrongDual 𝕜 p.Pre :=
    (φ.comp p.ofPre.toLinearMap).mkContinuous C₁ fun x ↦ by
      simpa [ofPre_apply, Pre.norm_def] using hφ x.toCarrier
  let ψ' : StrongDual 𝕜 q.Pre :=
    (ψ.comp q.ofPre.toLinearMap).mkContinuous C₂ fun y ↦ by
      simpa [ofPre_apply, Pre.norm_def] using hψ y.toCarrier
  have heq : TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ φ ψ) z =
      ψ' (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
        (TensorProduct.congr p.toPre q.toPre z) φ') := by
    induction z with
    | tmul x y =>
      simp [φ', ψ', TensorProduct.contractStrongDual_tmul, smul_eq_mul]
    | add u v hu hv => simp [hu, hv]
  rw [heq]
  have hφ'_norm : ‖φ'‖ ≤ C₁ := LinearMap.mkContinuous_norm_le _ hC₁ _
  have hψ'_norm : ‖ψ'‖ ≤ C₂ := LinearMap.mkContinuous_norm_le _ hC₂ _
  calc ‖ψ' (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
          (TensorProduct.congr p.toPre q.toPre z) φ')‖
      ≤ ‖ψ'‖ * ‖TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
          (TensorProduct.congr p.toPre q.toPre z) φ'‖ := ψ'.le_opNorm _
    _ ≤ ‖ψ'‖ * ((p.injectiveTensor q) z * ‖φ'‖) :=
          mul_le_mul_of_nonneg_left (TensorProduct.norm_contractStrongDual_apply_le _ φ')
            (norm_nonneg _)
    _ = (‖φ'‖ * ‖ψ'‖) * (p.injectiveTensor q) z := by ring
    _ ≤ (C₁ * C₂) * (p.injectiveTensor q) z := by gcongr

end InjectiveSeminormRCLike

end Seminorm

/-! ### Locally convex injective tensor product -/

namespace LocallyConvex

section InjectiveTensorAlgebra

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` equipped with the locally convex injective tensor
topology generated by all continuous injective cross-seminorms `p ⊗_ε q`. -/
structure InjectiveTensorProduct where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace InjectiveTensorProduct

/-- Forget the injective tensor topology wrapper. -/
def toEquiv : InjectiveTensorProduct 𝕜 E F ≃ E ⊗[𝕜] F :=
  ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `InjectiveTensorProduct 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (InjectiveTensorProduct 𝕜 E F) :=
  (toEquiv 𝕜 E F).addCommGroup

/-- Additive equivalence forgetting the injective tensor topology wrapper. -/
def toAddEquiv : InjectiveTensorProduct 𝕜 E F ≃+ E ⊗[𝕜] F :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `InjectiveTensorProduct 𝕜 E F`. -/
instance instModule : Module 𝕜 (InjectiveTensorProduct 𝕜 E F) :=
  (toAddEquiv 𝕜 E F).module 𝕜

/-- Linear equivalence `InjectiveTensorProduct 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F` forgetting topology. -/
def equiv : InjectiveTensorProduct 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }

/-- `ℝ`-module structure on `InjectiveTensorProduct 𝕜 E F` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (InjectiveTensorProduct 𝕜 E F) :=
  Module.compHom (InjectiveTensorProduct 𝕜 E F) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → InjectiveTensorProduct 𝕜 E F`. -/
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] :
    IsScalarTower ℝ 𝕜 (InjectiveTensorProduct 𝕜 E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `InjectiveTensorProduct 𝕜 E F` are equal when their underlying tensors
coincide. -/
@[ext]
theorem ext {u v : InjectiveTensorProduct 𝕜 E F}
    (h : u.toTensorProduct = v.toTensorProduct) : u = v :=
  (toEquiv 𝕜 E F).injective h

@[simp] theorem equiv_apply (u : InjectiveTensorProduct 𝕜 E F) :
    equiv 𝕜 E F u = u.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (z : E ⊗[𝕜] F) : (equiv 𝕜 E F).symm z = ⟨z⟩ := rfl

@[simp] theorem toTensorProduct_zero : (0 : InjectiveTensorProduct 𝕜 E F).toTensorProduct = 0 := rfl

@[simp] theorem toTensorProduct_add (u v : InjectiveTensorProduct 𝕜 E F) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_neg (u : InjectiveTensorProduct 𝕜 E F) :
    (-u).toTensorProduct = -u.toTensorProduct := rfl

@[simp] theorem toTensorProduct_sub (u v : InjectiveTensorProduct 𝕜 E F) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_smul (c : 𝕜) (u : InjectiveTensorProduct 𝕜 E F) :
    (c • u).toTensorProduct = c • u.toTensorProduct := rfl

@[simp] theorem mk_zero : (mk 0 : InjectiveTensorProduct 𝕜 E F) = 0 := rfl

@[simp] theorem mk_add (u v : E ⊗[𝕜] F) :
    (mk (u + v) : InjectiveTensorProduct 𝕜 E F) = mk u + mk v := rfl

@[simp] theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : InjectiveTensorProduct 𝕜 E F) = -mk u := rfl

@[simp] theorem mk_sub (u v : E ⊗[𝕜] F) :
    (mk (u - v) : InjectiveTensorProduct 𝕜 E F) = mk u - mk v := rfl

@[simp] theorem mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) :
    (mk (c • u) : InjectiveTensorProduct 𝕜 E F) = c • mk u := rfl

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensorProduct 𝕜 E F`. -/
def tmul : E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensorProduct 𝕜 E F :=
  (TensorProduct.mk 𝕜 E F).compr₂ (equiv 𝕜 E F).symm.toLinearMap

@[simp] theorem tmul_apply (x : E) (y : F) : tmul 𝕜 E F x y = ⟨x ⊗ₜ[𝕜] y⟩ := rfl

/-- Injective cross-seminorm on `InjectiveTensorProduct 𝕜 E F` associated to seminorms `p` and
`q`. -/
noncomputable def seminorm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    Seminorm 𝕜 (InjectiveTensorProduct 𝕜 E F) :=
  (p.injectiveTensor q).comp (equiv 𝕜 E F).toLinearMap

@[simp] theorem seminorm_apply (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (u : InjectiveTensorProduct 𝕜 E F) :
    seminorm p q u = (p.injectiveTensor q) u.toTensorProduct := rfl

/-- Two linear maps out of `InjectiveTensorProduct 𝕜 E F` agree when they agree on pure tensors. -/
@[ext]
theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {f g : InjectiveTensorProduct 𝕜 E F →ₗ[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with
  | tmul x y => exact h x y
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

section Topology

variable [TopologicalSpace E] [TopologicalSpace F]

variable (𝕜 E F) in
/-- The family of all continuous injective cross-seminorms on `InjectiveTensorProduct 𝕜 E F`. -/
noncomputable def seminormFamily :
    SeminormFamily 𝕜 (InjectiveTensorProduct 𝕜 E F)
      ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
  fun pq ↦ seminorm pq.1.val pq.2.val

@[simp] theorem seminormFamily_apply
    (pq : {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q})
    (u : InjectiveTensorProduct 𝕜 E F) :
    seminormFamily 𝕜 E F pq u = (pq.1.val.injectiveTensor pq.2.val) u.toTensorProduct := rfl

/-- The locally convex injective topology on `InjectiveTensorProduct 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InjectiveTensorProduct 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- `InjectiveTensorProduct 𝕜 E F` carries the `WithSeminorms` topology of
`seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩

/-- `InjectiveTensorProduct 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (InjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup

/-- Translation-invariant uniformity on `InjectiveTensorProduct 𝕜 E F`. -/
noncomputable instance instUniformSpace : UniformSpace (InjectiveTensorProduct 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace (InjectiveTensorProduct 𝕜 E F)

/-- `InjectiveTensorProduct 𝕜 E F` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (InjectiveTensorProduct 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup

/-- Scalar multiplication on `InjectiveTensorProduct 𝕜 E F` is jointly continuous. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (InjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

/-- Constant scalar multiplication on `InjectiveTensorProduct 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (InjectiveTensorProduct 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (InjectiveTensorProduct 𝕜 E F)

/-- Constant real scalar multiplication on `InjectiveTensorProduct 𝕜 E F` is uniformly
continuous. -/
noncomputable instance instUniformContinuousConstSMulReal [NormedAlgebra ℝ 𝕜] :
    UniformContinuousConstSMul ℝ (InjectiveTensorProduct 𝕜 E F) :=
  ⟨fun r ↦ by
    simpa only [← algebraMap_smul 𝕜 r] using
      uniformContinuous_const_smul (algebraMap ℝ 𝕜 r) (X := InjectiveTensorProduct 𝕜 E F)⟩

/-- `InjectiveTensorProduct 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (InjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

/-- `InjectiveTensorProduct 𝕜 E F` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (InjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

/-- For continuous `p` and `q`, `InjectiveTensorProduct.seminorm p q` is continuous. -/
@[fun_prop]
theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm p q) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuous_seminorm (⟨p, hp⟩, ⟨q, hq⟩)

/-- Two continuous linear maps out of `InjectiveTensorProduct 𝕜 E F` agree when they agree on pure
tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    {f g : InjectiveTensorProduct 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (linearMap_ext h)

/-- Joint continuity of the canonical bilinear map `(x, y) ↦ tmul 𝕜 E F x y`. -/
@[fun_prop]
theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [ContinuousAt, (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).tendsto_nhds]
  intro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ε hε
  have hp1 : Continuous fun z : E × F ↦ p (z.1 - x₀) :=
    hp.comp (continuous_fst.sub continuous_const)
  have hq1 : Continuous fun z : E × F ↦ q (z.2 - y₀) :=
    hq.comp (continuous_snd.sub continuous_const)
  have hcont : Continuous fun z : E × F ↦
      p (z.1 - x₀) * q (z.2 - y₀) + p (z.1 - x₀) * q y₀ + p x₀ * q (z.2 - y₀) :=
    ((hp1.mul hq1).add (hp1.mul continuous_const)).add (continuous_const.mul hq1)
  have hval : p (x₀ - x₀) * q (y₀ - y₀) + p (x₀ - x₀) * q y₀ + p x₀ * q (y₀ - y₀) = 0 := by simp
  filter_upwards [(hcont.tendsto (x₀, y₀)).eventually_lt_const (hval ▸ hε)] with z hz
  have hdiff : tmul 𝕜 E F z.1 z.2 - tmul 𝕜 E F x₀ y₀ =
      tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀) + tmul 𝕜 E F (z.1 - x₀) y₀ +
        tmul 𝕜 E F x₀ (z.2 - y₀) := by apply ext; simp [TensorProduct.tmul_sub]; abel
  rw [hdiff]
  have h1 := map_add_le_add (seminorm p q)
    (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀) + tmul 𝕜 E F (z.1 - x₀) y₀) (tmul 𝕜 E F x₀ (z.2 - y₀))
  have h2 := map_add_le_add (seminorm p q)
    (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀)) (tmul 𝕜 E F (z.1 - x₀) y₀)
  have h3 : seminorm p q (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀)) ≤ p (z.1 - x₀) * q (z.2 - y₀) :=
    p.injectiveTensor_apply_tmul_le q (z.1 - x₀) (z.2 - y₀)
  have h4 : seminorm p q (tmul 𝕜 E F (z.1 - x₀) y₀) ≤ p (z.1 - x₀) * q y₀ :=
    p.injectiveTensor_apply_tmul_le q (z.1 - x₀) y₀
  have h5 : seminorm p q (tmul 𝕜 E F x₀ (z.2 - y₀)) ≤ p x₀ * q (z.2 - y₀) :=
    p.injectiveTensor_apply_tmul_le q x₀ (z.2 - y₀)
  change seminorm p q _ < ε
  linarith

/-- Separate continuity of `y ↦ tmul 𝕜 E F x y` for fixed `x`. -/
@[fun_prop]
theorem continuous_tmul_right [ContinuousSub E] [ContinuousSub F] (x : E) :
    Continuous (tmul 𝕜 E F x) := continuous_tmul.comp (continuous_const.prodMk continuous_id)

/-- Separate continuity of `x ↦ tmul 𝕜 E F x y` for fixed `y`. -/
@[fun_prop]
theorem continuous_tmul_left [ContinuousSub E] [ContinuousSub F] (y : F) :
    Continuous (fun x ↦ tmul 𝕜 E F x y) :=
  continuous_tmul.comp (continuous_id.prodMk continuous_const)

end Topology

end InjectiveTensorProduct

end InjectiveTensorAlgebra

section InjectiveTensorMap

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

namespace InjectiveTensorProduct

/-- Functorial continuous linear map `f ⊗_ε g` between locally convex injective tensor products. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    InjectiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] InjectiveTensorProduct 𝕜 E₂ F₂ where
  toLinearMap :=
    (equiv 𝕜 E₂ F₂).symm.toLinearMap.comp
      ((TensorProduct.map f.toLinearMap g.toLinearMap).comp (equiv 𝕜 E₁ F₁).toLinearMap)
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
      fun ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ ↦ ?_
    refine ⟨{(⟨p₂.comp f.toLinearMap, hp₂.comp f.continuous⟩,
      ⟨q₂.comp g.toLinearMap, hq₂.comp g.continuous⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change (p₂.injectiveTensor q₂)
        (TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct) ≤
      ((p₂.comp f.toLinearMap).injectiveTensor (q₂.comp g.toLinearMap)) u.toTensorProduct
    simpa only [one_mul] using
      Seminorm.injectiveTensor_apply_map_le (p₁ := p₂.comp f.toLinearMap) (p₂ := p₂)
        (q₁ := q₂.comp g.toLinearMap) (q₂ := q₂) (f := f.toLinearMap) (g := g.toLinearMap)
        zero_le_one zero_le_one (fun _ ↦ by simp) (fun _ ↦ by simp) u.toTensorProduct

@[simp] theorem map_apply (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InjectiveTensorProduct 𝕜 E₁ F₁) :
    map f g u = ⟨TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := rfl

@[simp] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by apply ext; simp

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (InjectiveTensorProduct 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Functorial composition law for `InjectiveTensorProduct.map`. -/
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Canonical continuous swap map
`InjectiveTensorProduct 𝕜 E F →L[𝕜] InjectiveTensorProduct 𝕜 F E` over `[RCLike 𝕜]`. -/
noncomputable def commCLM {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    InjectiveTensorProduct 𝕜 E F →L[𝕜] InjectiveTensorProduct 𝕜 F E where
  toLinearMap := (equiv 𝕜 F E).symm.toLinearMap.comp
    ((TensorProduct.comm 𝕜 E F).toLinearMap.comp (equiv 𝕜 E F).toLinearMap)
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
      fun ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ ↦ ?_
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact (Seminorm.injectiveTensor_apply_comm p q u.toTensorProduct).le

@[grind =]
theorem commCLM_tmul {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (x : E) (y : F) :
    commCLM (𝕜 := 𝕜) (E := E) (F := F) (tmul 𝕜 E F x y) = tmul 𝕜 F E y x := by
  apply ext; simp [commCLM]

end InjectiveTensorProduct

end InjectiveTensorMap

end LocallyConvex

/-! ### Generating seminorm criteria for `InjectiveTensorProduct` -/

section WithSeminormsInjectiveTensor

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- If `E` and `F` carry directed generating seminorm families `p` and `q`, then the injective
tensor topology is generated by `(i, j) ↦ InjectiveTensorProduct.seminorm (p i) (q j)`. -/
theorem WithSeminorms.injectiveTensorProduct {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_dir : ∀ s : Finset ι, ∃ i : ι, ∃ C : ℝ≥0, s.sup p ≤ C • p i)
    (hq_dir : ∀ t : Finset κ, ∃ j : κ, ∃ C : ℝ≥0, t.sup q ≤ C • q j) :
    WithSeminorms (fun ij : ι × κ ↦
      LocallyConvex.InjectiveTensorProduct.seminorm (p ij.1) (q ij.2)) := by
  refine LocallyConvex.InjectiveTensorProduct.withSeminorms.congr ?_ ?_
  · intro ij
    exact ⟨{(⟨p ij.1, hp.continuous_seminorm ij.1⟩, ⟨q ij.2, hq.continuous_seminorm ij.2⟩)}, 1,
      fun u ↦ by simp [LocallyConvex.InjectiveTensorProduct.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    obtain ⟨i, D₁, hi⟩ := hp_dir s
    obtain ⟨j, D₂, hj⟩ := hq_dir t
    have hp_le : p' ≤ (C₁ * D₁) • p i := hs.trans (by
      rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hi C₁)
    have hq_le : q' ≤ (C₂ * D₂) • q j := ht.trans (by
      rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hj C₂)
    refine ⟨{(i, j)}, (C₁ * D₁) * (C₂ * D₂), fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    exact Seminorm.injectiveTensor_le_mul_smul hp_le hq_le u.toTensorProduct

/-- For any generating seminorm families `p` and `q`, the injective tensor topology is generated
by `(s, t) ↦ InjectiveTensorProduct.seminorm (s.sup p) (t.sup q)`. -/
theorem WithSeminorms.injectiveTensorProduct_finsetSup
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) :
    WithSeminorms (fun st : Finset ι × Finset κ ↦
      LocallyConvex.InjectiveTensorProduct.seminorm (st.1.sup p) (st.2.sup q)) := by
  refine LocallyConvex.InjectiveTensorProduct.withSeminorms.congr ?_ ?_
  · intro ⟨s, t⟩
    exact ⟨{(⟨s.sup p, hp.continuous_finsetSup_seminorm s⟩,
      ⟨t.sup q, hq.continuous_finsetSup_seminorm t⟩)}, 1,
      fun u ↦ by simp [LocallyConvex.InjectiveTensorProduct.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    refine ⟨{(s, t)}, C₁ * C₂, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    exact Seminorm.injectiveTensor_le_mul_smul hs ht u.toTensorProduct

/-- For monotone `ℕ`-indexed generating seminorm families `p` and `q`, the diagonal sequence
`k ↦ InjectiveTensorProduct.seminorm (p k) (q k)` generates the injective tensor topology. -/
theorem WithSeminorms.injectiveTensorProduct_monotone
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_mono : Monotone p) (hq_mono : Monotone q) :
    WithSeminorms (fun k : ℕ ↦ LocallyConvex.InjectiveTensorProduct.seminorm (p k) (q k)) := by
  have hp_dir : ∀ s : Finset ℕ, ∃ i : ℕ, ∃ C : ℝ≥0, s.sup p ≤ C • p i := fun s ↦
    ⟨s.sup id, 1, by
      rw [one_smul]; exact Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)⟩
  have hq_dir : ∀ t : Finset ℕ, ∃ j : ℕ, ∃ C : ℝ≥0, t.sup q ≤ C • q j := fun t ↦
    ⟨t.sup id, 1, by
      rw [one_smul]; exact Finset.sup_le fun j hj ↦ hq_mono (Finset.le_sup (f := id) hj)⟩
  refine (hp.injectiveTensorProduct hq hp_dir hq_dir).congr (fun k ↦ ⟨{(k, k)}, 1, by simp⟩) ?_
  intro ⟨i, j⟩
  refine ⟨{max i j}, 1, fun u ↦ ?_⟩
  rw [Finset.sup_singleton, one_smul]
  exact Seminorm.injectiveTensor_mono (hp_mono (le_max_left i j))
    (hq_mono (le_max_right i j)) u.toTensorProduct

end WithSeminormsInjectiveTensor

/-! ### Completed locally convex injective tensor product -/

namespace LocallyConvex

/-- The separated uniform completion `E ⊗̂_ε F` of `LocallyConvex.InjectiveTensorProduct 𝕜 E F`. -/
abbrev CompletedInjectiveTensorProduct (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  UniformSpace.Completion (InjectiveTensorProduct 𝕜 E F)

namespace CompletedInjectiveTensorProduct

section Basic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] CompletedInjectiveTensorProduct 𝕜 E F`. -/
noncomputable def tmul : E →ₗ[𝕜] F →ₗ[𝕜] CompletedInjectiveTensorProduct 𝕜 E F :=
  (InjectiveTensorProduct.tmul 𝕜 E F).compr₂
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := InjectiveTensorProduct 𝕜 E F)).toLinearMap

@[simp] theorem tmul_apply (x : E) (y : F) :
    tmul 𝕜 E F x y = ((InjectiveTensorProduct.tmul 𝕜 E F x y : InjectiveTensorProduct 𝕜 E F) :
      CompletedInjectiveTensorProduct 𝕜 E F) := rfl

/-- Joint continuity of `(x, y) ↦ CompletedInjectiveTensorProduct.tmul 𝕜 E F x y`. -/
@[fun_prop]
theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) :=
  (UniformSpace.Completion.continuous_coe _).comp InjectiveTensorProduct.continuous_tmul

/-- Continuous extension of `InjectiveTensorProduct.seminorm p q` to
`CompletedInjectiveTensorProduct 𝕜 E F`. -/
noncomputable def seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Seminorm 𝕜 (CompletedInjectiveTensorProduct 𝕜 E F) :=
  (InjectiveTensorProduct.seminorm p q).completion
    (InjectiveTensorProduct.continuous_seminorm hp hq)

@[simp] theorem seminorm_coe {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (u : InjectiveTensorProduct 𝕜 E F) :
    seminorm hp hq (u : CompletedInjectiveTensorProduct 𝕜 E F) =
      (p.injectiveTensor q) u.toTensorProduct :=
  Seminorm.completion_coe _ _ u

@[fun_prop] theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm hp hq) :=
  Seminorm.continuous_completion _ _

/-- Two continuous linear maps from `CompletedInjectiveTensorProduct 𝕜 E F` into a Hausdorff space
agree when they agree on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [T2Space G] {f g : CompletedInjectiveTensorProduct 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  have hz : f.comp (UniformSpace.Completion.toComplL (S := 𝕜)) =
      g.comp (UniformSpace.Completion.toComplL (S := 𝕜)) :=
    InjectiveTensorProduct.continuousLinearMap_ext fun x y ↦ by simpa using h x y
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a =>
    simpa only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL] using
      DFunLike.congr_fun hz a

/-- `CompletedInjectiveTensorProduct 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace :
    PolynormableSpace 𝕜 (CompletedInjectiveTensorProduct 𝕜 E F) :=
  InjectiveTensorProduct.withSeminorms.polynormableSpace_completion

/-- `CompletedInjectiveTensorProduct 𝕜 E F` is locally convex over `ℝ` for a normed `ℝ`-algebra
`𝕜`. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (CompletedInjectiveTensorProduct 𝕜 E F) :=
  (InjectiveTensorProduct.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion.toLocallyConvexSpace

end Basic

section BasicRCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Over `[RCLike 𝕜]`, `CompletedInjectiveTensorProduct.seminorm` satisfies the cross-norm
equality. -/
@[grind =]
theorem seminorm_tmul
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q) (x : E) (y : F) :
    seminorm hp hq (tmul 𝕜 E F x y) = p x * q y := by
  rw [tmul_apply, seminorm_coe, InjectiveTensorProduct.tmul_apply]
  exact p.injectiveTensor_tmul q x y

end BasicRCLike

section Map

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

/-- Functorial continuous linear extension
`f ⊗̂_ε g : CompletedInjectiveTensorProduct 𝕜 E₁ F₁ →L[𝕜]
  CompletedInjectiveTensorProduct 𝕜 E₂ F₂`. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    CompletedInjectiveTensorProduct 𝕜 E₁ F₁ →L[𝕜] CompletedInjectiveTensorProduct 𝕜 E₂ F₂ :=
  (InjectiveTensorProduct.map f g).completion

@[simp] theorem map_coe (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : InjectiveTensorProduct 𝕜 E₁ F₁) :
    map f g (u : CompletedInjectiveTensorProduct 𝕜 E₁ F₁) =
      ((InjectiveTensorProduct.map f g u : InjectiveTensorProduct 𝕜 E₂ F₂) :
        CompletedInjectiveTensorProduct 𝕜 E₂ F₂) := ContinuousLinearMap.completion_apply_coe _ u

@[grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by simp [tmul_apply]

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (CompletedInjectiveTensorProduct 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Functorial composition law for `CompletedInjectiveTensorProduct.map`. -/
theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end Map

end CompletedInjectiveTensorProduct

end LocallyConvex

/-- Generating cross-seminorm criterion for `CompletedInjectiveTensorProduct`. -/
theorem WithSeminorms.completedInjectiveTensorProduct {𝕜 E F ι κ : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_dir : ∀ s : Finset ι, ∃ i : ι, ∃ C : ℝ≥0, s.sup p ≤ C • p i)
    (hq_dir : ∀ t : Finset κ, ∃ j : κ, ∃ C : ℝ≥0, t.sup q ≤ C • q j) :
    WithSeminorms (fun ij : ι × κ ↦
      LocallyConvex.CompletedInjectiveTensorProduct.seminorm
        (hp.continuous_seminorm ij.1) (hq.continuous_seminorm ij.2)) :=
  (hp.injectiveTensorProduct hq hp_dir hq_dir).completion

/-! ### Canonical comparison map `E ⊗_π F → E ⊗_ε F` and Hausdorff permanence -/

namespace LocallyConvex

section ComparisonMap

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The canonical continuous linear identity map `E ⊗_π F →L[𝕜] E ⊗_ε F` witnessing that the
projective tensor topology is finer than the injective tensor topology. -/
noncomputable def ProjectiveTensor.toInjectiveTensorProduct :
    ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensorProduct 𝕜 E F where
  toLinearMap := (InjectiveTensorProduct.equiv 𝕜 E F).symm.toLinearMap.comp
    (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  cont := by
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
      InjectiveTensorProduct.withSeminorms _ fun pq ↦ ?_
    refine ⟨{pq}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact pq.1.val.injectiveTensor_le_projectiveTensor pq.2.val u.toTensorProduct

@[simp]
theorem ProjectiveTensor.toInjectiveTensorProduct_mk (z : E ⊗[𝕜] F) :
    ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F ⟨z⟩ = ⟨z⟩ := rfl

@[simp]
theorem ProjectiveTensor.toInjectiveTensorProduct_apply (u : ProjectiveTensor 𝕜 E F) :
    (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F u).toTensorProduct = u.toTensorProduct := rfl

@[simp]
theorem ProjectiveTensor.toInjectiveTensorProduct_tmul (x : E) (y : F) :
    ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F (ProjectiveTensor.tmul 𝕜 E F x y) =
      InjectiveTensorProduct.tmul 𝕜 E F x y := rfl

/-- The canonical comparison map `E ⊗_π F → E ⊗_ε F` is algebraically bijective. -/
theorem ProjectiveTensor.bijective_toInjectiveTensorProduct :
    Function.Bijective (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F) := by
  refine ⟨fun u v h ↦ ?_, fun v ↦ ⟨⟨v.toTensorProduct⟩, rfl⟩⟩
  exact ProjectiveTensor.ext (congrArg InjectiveTensorProduct.toTensorProduct h)

/-- Naturality of `ProjectiveTensor.toInjectiveTensorProduct` under continuous linear maps. -/
theorem ProjectiveTensor.toInjectiveTensorProduct_comp_map {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
    (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E₂ F₂).comp (ProjectiveTensor.map f g) =
      (InjectiveTensorProduct.map f g).comp (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E₁ F₁) :=
  ProjectiveTensor.continuousLinearMap_ext fun _ _ ↦ rfl

/-- The canonical continuous linear extension `E ⊗̂_π F →L[𝕜] E ⊗̂_ε F` between separated
completions. -/
noncomputable def CompletedProjectiveTensor.toCompletedInjectiveTensorProduct :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensorProduct 𝕜 E F :=
  (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F).completion

@[simp]
theorem CompletedProjectiveTensor.toCompletedInjectiveTensorProduct_coe
    (u : ProjectiveTensor 𝕜 E F) :
    CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F
      (u : CompletedProjectiveTensor 𝕜 E F) =
      ((ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F u : InjectiveTensorProduct 𝕜 E F) :
        CompletedInjectiveTensorProduct 𝕜 E F) :=
  ContinuousLinearMap.completion_apply_coe _ u

@[grind =]
theorem CompletedProjectiveTensor.toCompletedInjectiveTensorProduct_tmul (x : E) (y : F) :
    CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F
      (CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      CompletedInjectiveTensorProduct.tmul 𝕜 E F x y := by
  simp [CompletedProjectiveTensor.tmul_apply, CompletedInjectiveTensorProduct.tmul_apply]

end ComparisonMap

section HausdorffPermanence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Every nonzero algebraic tensor `z : E ⊗[𝕜] F` over spaces with separating continuous duals is
detected by a rank-one bilinear pairing `φ ⊗ ψ` with `φ : StrongDual 𝕜 E` and
`ψ : StrongDual 𝕜 F`. -/
theorem exists_strongDual_pair_lift_ne_zero [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F]
    {z : E ⊗[𝕜] F} (hz : z ≠ 0) :
    ∃ (φ : StrongDual 𝕜 E) (ψ : StrongDual 𝕜 F),
      TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ φ.toLinearMap ψ.toLinearMap) z ≠ 0 := by
  classical
  let bE := Module.Basis.ofVectorSpace 𝕜 E
  let bF := Module.Basis.ofVectorSpace 𝕜 F
  let b := bE.tensorProduct bF
  have hrepr_ne : b.repr z ≠ 0 := fun h ↦ hz (b.repr.injective (by simpa using h))
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ : ∃ p, b.repr z p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  let s := (b.repr z).support
  have hij₀_mem : (i₀, j₀) ∈ s := Finsupp.mem_support_iff.mpr hij₀
  let sE := s.image Prod.fst
  let sF := s.image Prod.snd
  let WE : Submodule 𝕜 E := Submodule.span 𝕜 (bE '' (sE : Set _))
  let WF : Submodule 𝕜 F := Submodule.span 𝕜 (bF '' (sF : Set _))
  have : FiniteDimensional 𝕜 WE :=
    FiniteDimensional.span_of_finite 𝕜 (sE.finite_toSet.image bE)
  have : FiniteDimensional 𝕜 WF :=
    FiniteDimensional.span_of_finite 𝕜 (sF.finite_toSet.image bF)
  obtain ⟨φ, hφ⟩ := ((SeparatingDual.dualMap_surjective_iff (R := 𝕜) (f := WE.subtype)).mpr
    (Submodule.subtype_injective WE)) ((bE.coord i₀).comp WE.subtype)
  obtain ⟨ψ, hψ⟩ := ((SeparatingDual.dualMap_surjective_iff (R := 𝕜) (f := WF.subtype)).mpr
    (Submodule.subtype_injective WF)) ((bF.coord j₀).comp WF.subtype)
  have hφ_b : ∀ i ∈ sE, φ (bE i) = if i = i₀ then 1 else 0 := fun i hi ↦ by
    have hmem : bE i ∈ WE := Submodule.subset_span (Set.mem_image_of_mem bE hi)
    have hval := LinearMap.congr_fun hφ ⟨bE i, hmem⟩
    simp only [Function.comp_apply, LinearMap.dualMap_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, LinearMap.comp_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self] at hval
    simpa [Finsupp.single_apply, eq_comm] using hval
  have hψ_b : ∀ j ∈ sF, ψ (bF j) = if j = j₀ then 1 else 0 := fun j hj ↦ by
    have hmem : bF j ∈ WF := Submodule.subset_span (Set.mem_image_of_mem bF hj)
    have hval := LinearMap.congr_fun hψ ⟨bF j, hmem⟩
    simp only [Function.comp_apply, LinearMap.dualMap_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, LinearMap.comp_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self] at hval
    simpa [Finsupp.single_apply, eq_comm] using hval
  have hz_eq : z = ∑ p ∈ s, b.repr z p • (bE p.1 ⊗ₜ[𝕜] bF p.2) := by
    conv_lhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by rw [Module.Basis.tensorProduct_apply]
  refine ⟨φ, ψ, ?_⟩
  rw [hz_eq, map_sum]
  have hterm : ∀ p ∈ s,
      TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ φ.toLinearMap ψ.toLinearMap)
        (b.repr z p • (bE p.1 ⊗ₜ[𝕜] bF p.2)) =
        if p = (i₀, j₀) then b.repr z (i₀, j₀) else 0 := fun p hp ↦ by
    rw [map_smul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      hφ_b p.1 (Finset.mem_image_of_mem Prod.fst hp),
      hψ_b p.2 (Finset.mem_image_of_mem Prod.snd hp)]
    rcases p with ⟨i, j⟩
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (i₀, j₀)]
  simp [hij₀_mem, hij₀]

/-- If `E` and `F` have separating continuous duals over `[RCLike 𝕜]`, then
`InjectiveTensorProduct 𝕜 E F` has a separating continuous dual. -/
instance InjectiveTensorProduct.instSeparatingDual [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F] :
    SeparatingDual 𝕜 (InjectiveTensorProduct 𝕜 E F) where
  exists_ne_zero' u hu := by
    have hz : u.toTensorProduct ≠ 0 := fun h ↦ hu (InjectiveTensorProduct.ext h)
    obtain ⟨φ, ψ, hne⟩ := exists_strongDual_pair_lift_ne_zero hz
    let p : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
    let q : Seminorm 𝕜 F := (normSeminorm 𝕜 𝕜).comp ψ.toLinearMap
    have hp : Continuous p := continuous_norm.comp φ.continuous
    have hq : Continuous q := continuous_norm.comp ψ.continuous
    let L : InjectiveTensorProduct 𝕜 E F →ₗ[𝕜] 𝕜 :=
      (TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ φ.toLinearMap ψ.toLinearMap)).comp
        (InjectiveTensorProduct.equiv 𝕜 E F).toLinearMap
    have hL_cont : Continuous L := by
      refine WithSeminorms.continuous_of_isBounded InjectiveTensorProduct.withSeminorms
        (norm_withSeminorms 𝕜 𝕜) L fun _ ↦ ?_
      refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun v ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change ‖TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ φ.toLinearMap ψ.toLinearMap)
          v.toTensorProduct‖ ≤ (p.injectiveTensor q) v.toTensorProduct
      simpa only [one_mul] using
        Seminorm.norm_lift_mul_le_injectiveTensor (p := p) (q := q)
          (φ := φ.toLinearMap) (ψ := ψ.toLinearMap) zero_le_one zero_le_one
          (fun x ↦ by simp [p]) (fun y ↦ by simp [q]) v.toTensorProduct
    exact ⟨⟨L, hL_cont⟩, hne⟩

/-- If `E` and `F` have separating continuous duals over `[RCLike 𝕜]`, then
`InjectiveTensorProduct 𝕜 E F` is Hausdorff. -/
instance InjectiveTensorProduct.instT2Space [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F] :
    T2Space (InjectiveTensorProduct 𝕜 E F) :=
  SeparatingDual.t2Space (R := 𝕜)

/-- If `E` and `F` have separating continuous duals over `[RCLike 𝕜]`, then
`ProjectiveTensor 𝕜 E F` has a separating continuous dual. -/
instance ProjectiveTensor.instSeparatingDualOfSeparatingDual
    [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F] :
    SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) where
  exists_ne_zero' u hu := by
    have hu' : ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F u ≠ 0 := fun h ↦
      hu (ProjectiveTensor.ext (congrArg InjectiveTensorProduct.toTensorProduct h))
    obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hu'
    exact ⟨f.comp (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F), hf⟩

/-- If `E` and `F` have separating continuous duals over `[RCLike 𝕜]`, then
`ProjectiveTensor 𝕜 E F` is Hausdorff. -/
instance ProjectiveTensor.instT2SpaceOfSeparatingDual [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F] :
    T2Space (ProjectiveTensor 𝕜 E F) :=
  SeparatingDual.t2Space (R := 𝕜)

/-- Every Hausdorff real-locally-convex space over `[RCLike 𝕜]` has a separating `𝕜`-dual. -/
theorem separatingDual_of_locallyConvexSpace
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : SeparatingDual 𝕜 E where
  exists_ne_zero' x hx := by
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
    refine ⟨f, fun hfx ↦ ?_⟩
    simp [hfx] at hf

end HausdorffPermanence

/-! ### Uncompleted vs. completed comparison homeomorphism and Grothendieck's `π = ε` -/

section ComparisonEquivalence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The uncompleted comparison map `E ⊗_π F → E ⊗_ε F` is a homeomorphism if and only if every
continuous projective cross-seminorm is dominated by a finite supremum of continuous injective
cross-seminorms. -/
theorem isHomeomorph_toInjectiveTensor_iff_seminorm :
    IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F) ↔
      ∀ (p : Seminorm 𝕜 E) (_ : Continuous p) (q : Seminorm 𝕜 F) (_ : Continuous q),
        ∃ (s : Finset ({p' : Seminorm 𝕜 E // Continuous p'} × {q' : Seminorm 𝕜 F // Continuous q'}))
          (C : ℝ≥0),
          ∀ z : E ⊗[𝕜] F,
            (p.projectiveTensor q) z ≤
              (C : ℝ) * (s.sup (fun pq ↦ pq.1.val.injectiveTensor pq.2.val)) z := by
  let invLM : InjectiveTensorProduct 𝕜 E F →ₗ[𝕜] ProjectiveTensor 𝕜 E F :=
    (ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
      (InjectiveTensorProduct.equiv 𝕜 E F).toLinearMap
  have hbij := ProjectiveTensor.bijective_toInjectiveTensorProduct 𝕜 E F
  constructor
  · intro hhom p hp q hq
    have hcont_inv : Continuous invLM := by
      have hinv_eq : (invLM : InjectiveTensorProduct 𝕜 E F → ProjectiveTensor 𝕜 E F) =
          (hhom.homeomorph _).symm := by
        funext u
        apply hbij.1
        change ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F (invLM u) =
          (hhom.homeomorph _) ((hhom.homeomorph _).symm u)
        rw [(hhom.homeomorph _).apply_symm_apply]
        rfl
      rw [hinv_eq]
      exact (hhom.homeomorph _).symm.continuous
    obtain ⟨s, C, -, hbound⟩ :=
      Seminorm.bound_of_continuous InjectiveTensorProduct.withSeminorms
        ((ProjectiveTensor.seminorm p q).comp invLM)
        ((ProjectiveTensor.continuous_seminorm hp hq).comp hcont_inv)
    refine ⟨s, C, fun z ↦ ?_⟩
    have hle : (p.projectiveTensor q) z ≤
        (C : ℝ) * (s.sup (InjectiveTensorProduct.seminormFamily 𝕜 E F)) ⟨z⟩ := hbound ⟨z⟩
    simpa only [Seminorm.finset_sup_apply, InjectiveTensorProduct.seminormFamily_apply] using hle
  · intro hdom
    have hcont_inv : Continuous invLM := by
      refine WithSeminorms.continuous_of_isBounded InjectiveTensorProduct.withSeminorms
        ProjectiveTensor.withSeminorms invLM fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
      obtain ⟨s, C, hs⟩ := hdom p hp q hq
      refine ⟨s, C, fun u ↦ ?_⟩
      change (p.projectiveTensor q) u.toTensorProduct ≤
        (C : ℝ) * (s.sup (InjectiveTensorProduct.seminormFamily 𝕜 E F)) u
      simpa only [Seminorm.finset_sup_apply, InjectiveTensorProduct.seminormFamily_apply] using
        hs u.toTensorProduct
    let h : ProjectiveTensor 𝕜 E F ≃ₜ InjectiveTensorProduct 𝕜 E F :=
      { toFun := ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F
        invFun := invLM
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F).continuous
        continuous_invFun := hcont_inv }
    exact h.isHomeomorph

/-- On factors with separating continuous duals, the uncompleted comparison map
`E ⊗_π F → E ⊗_ε F` is a homeomorphism if and only if the completed comparison map
`E ⊗̂_π F → E ⊗̂_ε F` is a homeomorphism. -/
theorem isHomeomorph_toInjectiveTensor_iff_completed
    [SeparatingDual 𝕜 E] [SeparatingDual 𝕜 F] :
    IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F) ↔
      IsHomeomorph (CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F) := by
  constructor
  · intro hhom
    let invCLM : InjectiveTensorProduct 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E F :=
      { toLinearMap :=
          (ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
            (InjectiveTensorProduct.equiv 𝕜 E F).toLinearMap
        cont := by
          have hinv_eq :
              (fun u : InjectiveTensorProduct 𝕜 E F ↦
                  (⟨u.toTensorProduct⟩ : ProjectiveTensor 𝕜 E F)) =
                (hhom.homeomorph _).symm := by
            funext u
            apply (ProjectiveTensor.bijective_toInjectiveTensorProduct 𝕜 E F).1
            change ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F ⟨u.toTensorProduct⟩ =
              (hhom.homeomorph _) ((hhom.homeomorph _).symm u)
            rw [(hhom.homeomorph _).apply_symm_apply]
            rfl
          change Continuous (fun u : InjectiveTensorProduct 𝕜 E F ↦
            (⟨u.toTensorProduct⟩ : ProjectiveTensor 𝕜 E F))
          rw [hinv_eq]
          exact (hhom.homeomorph _).symm.continuous }
    let f := CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F
    let g : CompletedInjectiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensor 𝕜 E F :=
      invCLM.completion
    have hgf : g.comp f = ContinuousLinearMap.id 𝕜 _ :=
      CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
        simp [f, g, CompletedProjectiveTensor.tmul_apply, invCLM]
    have hfg : f.comp g = ContinuousLinearMap.id 𝕜 _ :=
      CompletedInjectiveTensorProduct.continuousLinearMap_ext fun x y ↦ by
        simp [f, g, CompletedInjectiveTensorProduct.tmul_apply, invCLM]
    let e : CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] CompletedInjectiveTensorProduct 𝕜 E F :=
      ContinuousLinearEquiv.ofContinuousLinearMap f g hfg hgf
    exact e.toHomeomorph.isHomeomorph
  · intro hhom
    -- Both uncompleted spaces are Hausdorff, so they embed uniformly into their completions.
    have hEmbPi : IsEmbedding ((↑) : ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F) :=
      (UniformSpace.Completion.isUniformEmbedding_coe _).isEmbedding
    have hEmbEps :
        IsEmbedding
          ((↑) : InjectiveTensorProduct 𝕜 E F → CompletedInjectiveTensorProduct 𝕜 E F) :=
      (UniformSpace.Completion.isUniformEmbedding_coe _).isEmbedding
    have hcomp :
        ((↑) : InjectiveTensorProduct 𝕜 E F → CompletedInjectiveTensorProduct 𝕜 E F) ∘
          ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F =
          CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F ∘
            ((↑) : ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F) := by
      ext u
      simp
    have hind : IsInducing (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F) := by
      have h1 : IsInducing
          (((↑) : InjectiveTensorProduct 𝕜 E F → CompletedInjectiveTensorProduct 𝕜 E F) ∘
            ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F) := by
        rw [hcomp]
        exact hhom.isInducing.comp hEmbPi.isInducing
      exact hEmbEps.isInducing.of_comp_iff.mp h1
    let e := Equiv.ofBijective (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F)
      (ProjectiveTensor.bijective_toInjectiveTensorProduct 𝕜 E F)
    have hcont_inv : Continuous e.symm :=
      hind.continuous_iff.mpr (by
        have hcomp_id : (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F) ∘ e.symm = id := by
          funext u; exact e.apply_symm_apply u
        rw [hcomp_id]; exact continuous_id)
    exact (Homeomorph.mk e hind.continuous hcont_inv).isHomeomorph

end ComparisonEquivalence

end LocallyConvex

/-! ### Grothendieck's `π = ε` topological isomorphisms for nuclear spaces -/

section NuclearPiEqEps

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- **Grothendieck's `π = ε` topological isomorphism (uncompleted)**: when `E` is nuclear,
the canonical identity map `E ⊗_π F → E ⊗_ε F` is a continuous linear equivalence for every
locally convex space `F`. -/
noncomputable def IsNuclearSpace.projectiveToInjectiveCLE :
    LocallyConvex.ProjectiveTensor 𝕜 E F ≃L[𝕜] LocallyConvex.InjectiveTensorProduct 𝕜 E F :=
  let invLM :
      LocallyConvex.InjectiveTensorProduct 𝕜 E F →ₗ[𝕜] LocallyConvex.ProjectiveTensor 𝕜 E F :=
    (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
      (LocallyConvex.InjectiveTensorProduct.equiv 𝕜 E F).toLinearMap
  have hinv_cont : Continuous invLM := by
    refine WithSeminorms.continuous_of_isBounded LocallyConvex.InjectiveTensorProduct.withSeminorms
      LocallyConvex.ProjectiveTensor.withSeminorms invLM fun ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ ↦ ?_
    obtain ⟨q, hq_cont, -, C, hC, hpi⟩ :=
      IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor (𝕜 := 𝕜) (E := E) (F := F) hp r
    refine ⟨{(⟨q, hq_cont⟩, ⟨r, hr⟩)}, ⟨C, hC⟩, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    change (p.projectiveTensor r) u.toTensorProduct ≤ C * (q.injectiveTensor r) u.toTensorProduct
    exact hpi u.toTensorProduct
  ContinuousLinearEquiv.ofContinuousLinearMap
    (LocallyConvex.ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F)
    ⟨invLM, hinv_cont⟩ (by ext x y; rfl) (by ext x y; rfl)

@[simp]
theorem IsNuclearSpace.projectiveToInjectiveCLE_apply
    (u : LocallyConvex.ProjectiveTensor 𝕜 E F) :
    IsNuclearSpace.projectiveToInjectiveCLE u =
      LocallyConvex.ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F u := rfl

@[simp]
theorem IsNuclearSpace.projectiveToInjectiveCLE_tmul (x : E) (y : F) :
    IsNuclearSpace.projectiveToInjectiveCLE (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y) =
      LocallyConvex.InjectiveTensorProduct.tmul 𝕜 E F x y := rfl

@[simp]
theorem IsNuclearSpace.projectiveToInjectiveCLE_symm_mk (z : E ⊗[𝕜] F) :
    (IsNuclearSpace.projectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm ⟨z⟩ = ⟨z⟩ := rfl

@[simp]
theorem IsNuclearSpace.projectiveToInjectiveCLE_symm_tmul (x : E) (y : F) :
    (IsNuclearSpace.projectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm
      (LocallyConvex.InjectiveTensorProduct.tmul 𝕜 E F x y) =
      LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y := rfl

/-- **Grothendieck's `π = ε` topological isomorphism (completed)**: when `E` is nuclear,
the canonical comparison map `E ⊗̂_π F → E ⊗̂_ε F` is a continuous linear equivalence for every
locally convex space `F`. -/
noncomputable def IsNuclearSpace.completedProjectiveToInjectiveCLE :
    LocallyConvex.CompletedProjectiveTensor 𝕜 E F ≃L[𝕜]
      LocallyConvex.CompletedInjectiveTensorProduct 𝕜 E F :=
  let e := IsNuclearSpace.projectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)
  let f := LocallyConvex.CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F
  let g : LocallyConvex.CompletedInjectiveTensorProduct 𝕜 E F →L[𝕜]
      LocallyConvex.CompletedProjectiveTensor 𝕜 E F := e.symm.toContinuousLinearMap.completion
  have hgf : g.comp f = ContinuousLinearMap.id 𝕜 _ :=
    LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
      simp [f, g, e, LocallyConvex.CompletedProjectiveTensor.tmul_apply]
  have hfg : f.comp g = ContinuousLinearMap.id 𝕜 _ :=
    LocallyConvex.CompletedInjectiveTensorProduct.continuousLinearMap_ext fun x y ↦ by
      simp [f, g, e, LocallyConvex.CompletedInjectiveTensorProduct.tmul_apply]
  ContinuousLinearEquiv.ofContinuousLinearMap f g hfg hgf

@[simp]
theorem IsNuclearSpace.completedProjectiveToInjectiveCLE_apply
    (u : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :
    IsNuclearSpace.completedProjectiveToInjectiveCLE u =
      LocallyConvex.CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F u := rfl

@[grind =]
theorem IsNuclearSpace.completedProjectiveToInjectiveCLE_tmul (x : E) (y : F) :
    IsNuclearSpace.completedProjectiveToInjectiveCLE
      (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      LocallyConvex.CompletedInjectiveTensorProduct.tmul 𝕜 E F x y := by
  simp [completedProjectiveToInjectiveCLE_apply]

@[grind =]
theorem IsNuclearSpace.completedProjectiveToInjectiveCLE_symm_tmul (x : E) (y : F) :
    (IsNuclearSpace.completedProjectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm
      (LocallyConvex.CompletedInjectiveTensorProduct.tmul 𝕜 E F x y) =
      LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y := by
  apply (IsNuclearSpace.completedProjectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).injective
  simp

end NuclearPiEqEps
