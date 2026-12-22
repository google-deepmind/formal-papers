module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Bochner Tensor Norm `Δ_p` and `L^p(μ) ⊗^{Δ_p} L^p(ν) ≃ L^p(μ × ν)`

For `(α, μ)`, `1 ≤ p ≤ ∞`, and a `𝕜`-Banach space `X` (`[RCLike 𝕜]`), `Lp 𝕜 p μ ⊗[𝕜] X` injects
linearly into `Lp X p μ` via `f ⊗ₜ x ↦ (s ↦ f s • x)`. Pulling back the `Lp X p μ` norm defines
the Bochner tensor norm `Δ_p` (`PaperLib.MeasureTheory.Lp.deltaPSeminorm`), with normed carrier
`PaperLib.MeasureTheory.Lp.DeltaPTensor` and completion
`PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor`.

For `1 ≤ p < ∞` and `σ`-finite `μ`, `ν`, Tonelli extends `f ⊗ₜ g ↦ ((s, t) ↦ f s * g t)` to a
linear isometric equivalence `CompletedDeltaPTensor 𝕜 p μ (Lp 𝕜 p ν) ≃ₗᵢ[𝕜] Lp 𝕜 p (μ.prod ν)`
(Defant–Floret §7.2).

## Main declarations

* `PaperLib.MeasureTheory.eLpNorm_smul_const`, `PaperLib.MeasureTheory.MemLp.smul_const`
* `PaperLib.MeasureTheory.Lp.smulConst`, `PaperLib.MeasureTheory.Lp.smulConstBil`,
  `PaperLib.MeasureTheory.Lp.norm_smulConst`, `PaperLib.MeasureTheory.Lp.bochnerTensorMap`,
  `PaperLib.MeasureTheory.Lp.bochnerTensorMap_injective`
* `PaperLib.MeasureTheory.Lp.deltaPSeminorm`, `PaperLib.MeasureTheory.Lp.DeltaPTensor`,
  `PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor`,
  `PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.toLp`
* `PaperLib.MeasureTheory.Lp.prodMulBil`, `PaperLib.MeasureTheory.Lp.prodTensorMap`,
  `PaperLib.MeasureTheory.Lp.norm_prodTensorMap`,
  `PaperLib.MeasureTheory.Lp.denseRange_prodTensorMap`,
  `PaperLib.MeasureTheory.Lp.CompletedDeltaPTensor.prodLpEquiv`
* `PaperLib.MeasureTheory.Lp.exists_nontrivial_deltaPTensor_count_finTwo`

## References

* A. Defant and K. Floret, *Tensor Norms and Operator Ideals*, North-Holland, 1993, §7.2.
* Mohit, Ranjana Jain, *Birkhoff-James orthogonality in certain tensor products of Banach
  spaces*, arXiv:2210.13789 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal TensorProduct Topology

namespace PaperLib
namespace MeasureTheory

open _root_.MeasureTheory

section SmulConst
variable {𝕜 α X : Type*} [NormedDivisionRing 𝕜] [MeasurableSpace α] {p : ℝ≥0∞} {μ : Measure α}
  [NormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]

/-- Scaling an `AEStronglyMeasurable` scalar function by `x : X` multiplies its `eLpNorm` by
`‖x‖ₑ`. -/
theorem eLpNorm_smul_const {f : α → 𝕜} (hf : AEStronglyMeasurable f μ) (x : X) :
    eLpNorm (fun s ↦ f s • x) p μ = eLpNorm f p μ * ‖x‖ₑ := by
  calc eLpNorm (fun s ↦ f s • x) p μ
      = eLpNorm (fun s ↦ ‖x‖ₑ * ‖f s‖ₑ) p μ :=
        eLpNorm_congr_eNorm_ae (hf.smul_const x) (hf.eNorm.const_mul ‖x‖ₑ).aestronglyMeasurable
          (Filter.Eventually.of_forall fun s ↦ by simp [eNorm_smul, mul_comm])
    _ = ‖x‖ₑ * eLpNorm (fun s ↦ ‖f s‖ₑ) p μ :=
        eLpNorm_const_mul_ennreal hf.eNorm.aestronglyMeasurable
    _ = eLpNorm f p μ * ‖x‖ₑ := by rw [eLpNorm_eNorm _ hf, mul_comm]

/-- If `f : α → 𝕜` belongs to `ℒᵖ(μ)`, then `s ↦ f s • x` belongs to `ℒᵖ(μ; X)`. -/
theorem MemLp.smul_const {f : α → 𝕜} (hf : MemLp f p μ) (x : X) :
    MemLp (fun s ↦ f s • x) p μ := by
  by_cases hp : p = 0
  · subst hp
    rw [memLp_zero_iff] at hf ⊢
    refine ⟨hf.1.smul_const x, lt_of_le_of_lt (measure_mono fun s hs ↦ ?_) hf.2⟩
    simp only [Function.mem_support, eNorm_smul, ne_eq, mul_eq_zero, not_or] at hs ⊢
    exact hs.1
  · rw [memLp_iff_eLpNorm_of_ne_zero hp, eLpNorm_smul_const hf.aestronglyMeasurable]
    exact ENNReal.mul_lt_top ((memLp_iff_eLpNorm_of_ne_zero hp).mp hf) eNorm_lt_top

end SmulConst

namespace Lp

/-! ### Bochner Tensor Injection -/

section BochnerInjection
variable {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α] {p : ℝ≥0∞} {μ : Measure α}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Send `(f, x) : Lp 𝕜 p μ × X` to the Bochner `Lp` element `s ↦ f s • x`. -/
noncomputable def smulConst (f : Lp 𝕜 p μ) (x : X) : Lp X p μ :=
  (MemLp.smul_const (_root_.MeasureTheory.Lp.memLp f) x).toLp (fun s ↦ f s • x)

theorem smulConst_def (f : Lp 𝕜 p μ) (x : X) :
    smulConst f x =
      (MemLp.smul_const (_root_.MeasureTheory.Lp.memLp f) x).toLp (fun s ↦ f s • x) := by rfl

theorem coeFn_smulConst (f : Lp 𝕜 p μ) (x : X) :
    ⇑(smulConst f x) =ᵐ[μ] fun s ↦ f s • x := MemLp.coeFn_toLp _

/-- Left additivity of `PaperLib.MeasureTheory.Lp.smulConst`. -/
theorem smulConst_add_left (f₁ f₂ : Lp 𝕜 p μ) (x : X) :
    smulConst (f₁ + f₂) x = smulConst f₁ x + smulConst f₂ x := by
  ext1; filter_upwards [coeFn_smulConst (f₁ + f₂) x, coeFn_smulConst f₁ x, coeFn_smulConst f₂ x,
    _root_.MeasureTheory.Lp.coeFn_add f₁ f₂,
    _root_.MeasureTheory.Lp.coeFn_add (smulConst f₁ x) (smulConst f₂ x)] with _ h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, add_smul]

/-- Left homogeneity of `PaperLib.MeasureTheory.Lp.smulConst`. -/
theorem smulConst_smul_left (c : 𝕜) (f : Lp 𝕜 p μ) (x : X) :
    smulConst (c • f) x = c • smulConst f x := by
  ext1; filter_upwards [coeFn_smulConst (c • f) x, coeFn_smulConst f x,
    _root_.MeasureTheory.Lp.coeFn_smul c f,
    _root_.MeasureTheory.Lp.coeFn_smul c (smulConst f x)] with _ h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, smul_smul]

/-- Right additivity of `PaperLib.MeasureTheory.Lp.smulConst`. -/
theorem smulConst_add_right (f : Lp 𝕜 p μ) (x₁ x₂ : X) :
    smulConst f (x₁ + x₂) = smulConst f x₁ + smulConst f x₂ := by
  ext1; filter_upwards [coeFn_smulConst f (x₁ + x₂), coeFn_smulConst f x₁,
    coeFn_smulConst f x₂,
    _root_.MeasureTheory.Lp.coeFn_add (smulConst f x₁) (smulConst f x₂)] with _ h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, smul_add]

/-- Right homogeneity of `PaperLib.MeasureTheory.Lp.smulConst`. -/
theorem smulConst_smul_right (c : 𝕜) (f : Lp 𝕜 p μ) (x : X) :
    smulConst f (c • x) = c • smulConst f x := by
  ext1; filter_upwards [coeFn_smulConst f (c • x), coeFn_smulConst f x,
    _root_.MeasureTheory.Lp.coeFn_smul c (smulConst f x)] with _ h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, smul_smul, mul_comm, smul_smul]

/-- The crossnorm identity `‖smulConst f x‖ = ‖f‖ * ‖x‖`. -/
@[simp] theorem norm_smulConst (f : Lp 𝕜 p μ) (x : X) : ‖smulConst f x‖ = ‖f‖ * ‖x‖ := by
  rw [smulConst_def, _root_.MeasureTheory.Lp.norm_toLp,
    eLpNorm_smul_const (_root_.MeasureTheory.Lp.aestronglyMeasurable f) x,
    ENNReal.toReal_mul, _root_.MeasureTheory.Lp.norm_def, toReal_eNorm]

variable (𝕜 p μ X) in
/-- Bilinear map `(f, x) ↦ (s ↦ f s • x)` from `Lp 𝕜 p μ` and `X` into `Lp X p μ`. -/
noncomputable def smulConstBil : Lp 𝕜 p μ →ₗ[𝕜] X →ₗ[𝕜] Lp X p μ :=
  LinearMap.mk₂ 𝕜 smulConst smulConst_add_left smulConst_smul_left
    smulConst_add_right smulConst_smul_right

@[simp] theorem smulConstBil_apply (f : Lp 𝕜 p μ) (x : X) :
    smulConstBil 𝕜 p μ X f x = smulConst f x := by rfl

@[simp] theorem smulConst_zero_left (x : X) : smulConst (0 : Lp 𝕜 p μ) x = 0 :=
  DFunLike.congr_fun (smulConstBil 𝕜 p μ X).map_zero x

@[simp] theorem smulConst_zero_right (f : Lp 𝕜 p μ) : smulConst f (0 : X) = 0 :=
  (smulConstBil 𝕜 p μ X f).map_zero

variable (𝕜 p μ X) in
/-- Canonical `𝕜`-linear Bochner injection `Lp 𝕜 p μ ⊗[𝕜] X →ₗ[𝕜] Lp X p μ`. -/
noncomputable def bochnerTensorMap : Lp 𝕜 p μ ⊗[𝕜] X →ₗ[𝕜] Lp X p μ :=
  TensorProduct.lift (smulConstBil 𝕜 p μ X)

theorem bochnerTensorMap_def :
    bochnerTensorMap 𝕜 p μ X = TensorProduct.lift (smulConstBil 𝕜 p μ X) := by rfl

@[simp, grind =] theorem bochnerTensorMap_tmul (f : Lp 𝕜 p μ) (x : X) :
    bochnerTensorMap 𝕜 p μ X (f ⊗ₜ[𝕜] x) = smulConst f x := by rfl

variable (𝕜 p μ X) in
/-- The Bochner tensor map `Lp 𝕜 p μ ⊗[𝕜] X →ₗ[𝕜] Lp X p μ` is injective. -/
theorem bochnerTensorMap_injective : Function.Injective (bochnerTensorMap 𝕜 p μ X) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  obtain ⟨X₀, _, hu₀⟩ :=
    TensorProduct.exists_finite_submodule_right_of_setFinite {u} (Set.finite_singleton u)
  obtain ⟨u₀, rfl⟩ := hu₀ rfl
  let b := Module.finBasis 𝕜 X₀
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b u₀
  suffices hzero : ∀ i, c i = 0 by have hc : c = 0 := Finsupp.ext hzero; simp [hc]
  have hcoe : bochnerTensorMap 𝕜 p μ X (X₀.subtype.lTensor (Lp 𝕜 p μ)
      (c.sum fun i f ↦ f ⊗ₜ b i)) = ∑ i ∈ c.support, smulConst (c i) (b i : X) := by
    simp [Finsupp.sum]
  have hsum_ae : ∀ᵐ s ∂μ, ∑ i ∈ c.support, (c i s) • (b i : X) = 0 := by
    filter_upwards [_root_.MeasureTheory.Lp.coeFn_fun_finsetSum c.support
        (fun i ↦ smulConst (c i) (b i : X)),
      _root_.MeasureTheory.Lp.coeFn_zero X p μ,
      ae_all_iff.2 fun i ↦ coeFn_smulConst (c i) (b i : X)]
      with s hs h0 hc
    have hval : (∑ i ∈ c.support, smulConst (c i) (b i : X)) s = 0 := by
      rw [← hcoe, hu]; exact h0
    rw [hs] at hval; simpa [hc] using hval
  have hcoord_ae : ∀ᵐ s ∂μ, ∀ i ∈ c.support, c i s = 0 := by
    filter_upwards [hsum_ae] with s hs
    exact linearIndependent_iff'.mp b.linearIndependent c.support (fun i ↦ c i s)
      (X₀.subtype_injective (by simpa using hs))
  intro i; by_cases hi : i ∈ c.support
  · exact _root_.MeasureTheory.Lp.eq_zero_iff_ae_eq_zero.2 (hcoord_ae.mono fun s hs ↦ hs i hi)
  · exact Finsupp.notMem_support_iff.1 hi

end BochnerInjection

/-! ### The `Δ_p` Norm, `DeltaPTensor`, and `CompletedDeltaPTensor` -/

section DeltaPSeminorm
variable (𝕜 : Type*) {α : Type*} [RCLike 𝕜] [MeasurableSpace α] (p : ℝ≥0∞) (μ : Measure α)
  (X : Type*) [Fact (1 ≤ p)] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- The Bochner tensor seminorm `Δ_p` on `Lp 𝕜 p μ ⊗[𝕜] X`. -/
noncomputable def deltaPSeminorm : Seminorm 𝕜 (Lp 𝕜 p μ ⊗[𝕜] X) :=
  (normSeminorm 𝕜 (Lp X p μ)).comp (bochnerTensorMap 𝕜 p μ X)
variable {𝕜 p μ X}
theorem deltaPSeminorm_def :
    deltaPSeminorm 𝕜 p μ X = (normSeminorm 𝕜 (Lp X p μ)).comp (bochnerTensorMap 𝕜 p μ X) := by
  rfl

theorem deltaPSeminorm_apply (u : Lp 𝕜 p μ ⊗[𝕜] X) :
    deltaPSeminorm 𝕜 p μ X u = ‖bochnerTensorMap 𝕜 p μ X u‖ := by rfl

@[simp, grind =] theorem deltaPSeminorm_tmul (f : Lp 𝕜 p μ) (x : X) :
    deltaPSeminorm 𝕜 p μ X (f ⊗ₜ[𝕜] x) = ‖f‖ * ‖x‖ := by simp [deltaPSeminorm_apply]

@[simp, grind =] theorem deltaPSeminorm_eq_zero_iff {u : Lp 𝕜 p μ ⊗[𝕜] X} :
    deltaPSeminorm 𝕜 p μ X u = 0 ↔ u = 0 := by
  rw [deltaPSeminorm_apply, norm_eq_zero,
    (bochnerTensorMap_injective 𝕜 p μ X).eq_iff' (map_zero _)]
end DeltaPSeminorm

section DeltaPTensorDef
variable (𝕜 : Type*) {α : Type*} [RCLike 𝕜] [MeasurableSpace α] (p : ℝ≥0∞) (μ : Measure α)
  (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- The algebraic tensor product `Lp 𝕜 p μ ⊗[𝕜] X` equipped with the Bochner tensor norm `Δ_p`. -/
structure DeltaPTensor where
  /-- The underlying element of the algebraic tensor product `Lp 𝕜 p μ ⊗[𝕜] X`. -/
  toTensorProduct : Lp 𝕜 p μ ⊗[𝕜] X
namespace DeltaPTensor
/-- Forget the `Δ_p` norm wrapper. -/
@[expose] def equiv : DeltaPTensor 𝕜 p μ X ≃ Lp 𝕜 p μ ⊗[𝕜] X where
  toFun := toTensorProduct; invFun := mk; left_inv _ := rfl; right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (DeltaPTensor 𝕜 p μ X) :=
  (equiv 𝕜 p μ X).addCommGroup

/-- Forget the `Δ_p` norm wrapper and retain the additive structure. -/
@[expose] def addEquiv : DeltaPTensor 𝕜 p μ X ≃+ Lp 𝕜 p μ ⊗[𝕜] X where
  toEquiv := equiv 𝕜 p μ X; map_add' _ _ := rfl

instance instModule : Module 𝕜 (DeltaPTensor 𝕜 p μ X) := (addEquiv 𝕜 p μ X).module 𝕜

/-- Linear equivalence between `DeltaPTensor 𝕜 p μ X` and `Lp 𝕜 p μ ⊗[𝕜] X`. -/
@[expose] def linearEquiv : DeltaPTensor 𝕜 p μ X ≃ₗ[𝕜] Lp 𝕜 p μ ⊗[𝕜] X where
  toAddEquiv := addEquiv 𝕜 p μ X; map_smul' _ _ := rfl
variable {𝕜 p μ X}
@[simp] theorem equiv_apply (u : DeltaPTensor 𝕜 p μ X) :
    equiv 𝕜 p μ X u = u.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (u : Lp 𝕜 p μ ⊗[𝕜] X) : (equiv 𝕜 p μ X).symm u = mk u := rfl

@[simp] theorem addEquiv_apply (u : DeltaPTensor 𝕜 p μ X) :
    addEquiv 𝕜 p μ X u = u.toTensorProduct := rfl

@[simp] theorem addEquiv_symm_apply (u : Lp 𝕜 p μ ⊗[𝕜] X) :
    (addEquiv 𝕜 p μ X).symm u = mk u := rfl

@[simp] theorem linearEquiv_apply (u : DeltaPTensor 𝕜 p μ X) :
    linearEquiv 𝕜 p μ X u = u.toTensorProduct := rfl

@[simp] theorem linearEquiv_symm_apply (u : Lp 𝕜 p μ ⊗[𝕜] X) :
    (linearEquiv 𝕜 p μ X).symm u = ⟨u⟩ := rfl

@[simp] theorem toTensorProduct_zero : (0 : DeltaPTensor 𝕜 p μ X).toTensorProduct = 0 := rfl

@[simp] theorem toTensorProduct_add (u v : DeltaPTensor 𝕜 p μ X) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_smul (a : 𝕜) (u : DeltaPTensor 𝕜 p μ X) :
    (a • u).toTensorProduct = a • u.toTensorProduct := rfl

@[simp] theorem mk_zero : (mk 0 : DeltaPTensor 𝕜 p μ X) = 0 := rfl

@[simp] theorem mk_add (u v : Lp 𝕜 p μ ⊗[𝕜] X) :
    (mk (u + v) : DeltaPTensor 𝕜 p μ X) = mk u + mk v := rfl

@[simp] theorem mk_smul (a : 𝕜) (u : Lp 𝕜 p μ ⊗[𝕜] X) :
    (mk (a • u) : DeltaPTensor 𝕜 p μ X) = a • mk u := rfl

/-- Two elements of `DeltaPTensor 𝕜 p μ X` are equal iff their underlying tensors are equal. -/
@[ext] theorem ext {u v : DeltaPTensor 𝕜 p μ X}
    (h : u.toTensorProduct = v.toTensorProduct) : u = v := (equiv 𝕜 p μ X).injective h
section Normed
variable [Fact (1 ≤ p)]
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (DeltaPTensor 𝕜 p μ X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ deltaPSeminorm 𝕜 p μ X u.toTensorProduct
      map_zero' := map_zero _
      add_le' := fun _ _ ↦ map_add_le_add _ _ _
      neg' := fun _ ↦ map_neg_eq_map _ _
      eq_zero_of_map_eq_zero' := fun _ hu ↦ ext (deltaPSeminorm_eq_zero_iff.1 hu) }

theorem norm_def (u : DeltaPTensor 𝕜 p μ X) :
    ‖u‖ = deltaPSeminorm 𝕜 p μ X u.toTensorProduct := by rfl

noncomputable instance instNormedSpace : NormedSpace 𝕜 (DeltaPTensor 𝕜 p μ X) where
  norm_smul_le a u := by
    simp only [norm_def]; exact (map_smul_eq_mul _ a u.toTensorProduct).le

@[simp] theorem norm_mk_tmul (f : Lp 𝕜 p μ) (x : X) :
    ‖(⟨f ⊗ₜ[𝕜] x⟩ : DeltaPTensor 𝕜 p μ X)‖ = ‖f‖ * ‖x‖ :=
  (norm_def _).trans (deltaPSeminorm_tmul f x)

/-- Two bounded operators out of `DeltaPTensor` agree when they agree on pure tensors. -/
@[ext] theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M] {l l' : DeltaPTensor 𝕜 p μ X →L[𝕜] M}
    (h : ∀ f x, l ⟨f ⊗ₜ[𝕜] x⟩ = l' ⟨f ⊗ₜ[𝕜] x⟩) : l = l' := by
  ext ⟨u⟩; induction u with
  | tmul f x => exact h f x
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

variable (𝕜 p μ X) in
/-- The canonical linear isometric embedding `DeltaPTensor 𝕜 p μ X →ₗᵢ[𝕜] Lp X p μ`. -/
noncomputable def toLp : DeltaPTensor 𝕜 p μ X →ₗᵢ[𝕜] Lp X p μ where
  __ := bochnerTensorMap 𝕜 p μ X ∘ₗ (linearEquiv 𝕜 p μ X).toLinearMap
  norm_map' _ := rfl

theorem toLp_apply (u : DeltaPTensor 𝕜 p μ X) :
    toLp 𝕜 p μ X u = bochnerTensorMap 𝕜 p μ X u.toTensorProduct := by rfl

@[simp] theorem toLp_mk_tmul (f : Lp 𝕜 p μ) (x : X) :
    toLp 𝕜 p μ X ⟨f ⊗ₜ[𝕜] x⟩ = smulConst f x := by rfl
end Normed
end DeltaPTensor
end DeltaPTensorDef

/-- The completed Bochner tensor product `Lp 𝕜 p μ ⊗^{Δ_p} X`. -/
abbrev CompletedDeltaPTensor (𝕜 : Type*) {α : Type*} [RCLike 𝕜] [MeasurableSpace α]
    (p : ℝ≥0∞) (μ : Measure α) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] := UniformSpace.Completion (DeltaPTensor 𝕜 p μ X)

namespace CompletedDeltaPTensor
open UniformSpace
variable {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α] {p : ℝ≥0∞} {μ : Measure α}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fact (1 ≤ p)]
/-- Two bounded operators from `CompletedDeltaPTensor` to a Hausdorff space agree when they agree
on pure tensors. -/
@[ext] theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M] [T2Space M] {l l' : CompletedDeltaPTensor 𝕜 p μ X →L[𝕜] M}
    (h : ∀ f x, l (⟨f ⊗ₜ[𝕜] x⟩ : DeltaPTensor 𝕜 p μ X) =
      l' (⟨f ⊗ₜ[𝕜] x⟩ : DeltaPTensor 𝕜 p μ X)) : l = l' := by
  have h' : l ∘L Completion.toComplL = l' ∘L Completion.toComplL :=
    DeltaPTensor.continuousLinearMap_ext fun f x ↦ by simpa using h f x
  exact DFunLike.coe_injective <|
    Completion.ext l.continuous l'.continuous fun u ↦ by simpa using congr($h' u)

variable (𝕜 p μ X) in
/-- The canonical linear isometric embedding `CompletedDeltaPTensor 𝕜 p μ X →ₗᵢ[𝕜] Lp X p μ`. -/
noncomputable def toLp [CompleteSpace X] : CompletedDeltaPTensor 𝕜 p μ X →ₗᵢ[𝕜] Lp X p μ :=
  (DeltaPTensor.toLp 𝕜 p μ X).fromCompletion

@[simp] theorem toLp_coe [CompleteSpace X] (u : DeltaPTensor 𝕜 p μ X) :
    toLp 𝕜 p μ X u = DeltaPTensor.toLp 𝕜 p μ X u :=
  LinearIsometry.fromCompletion_apply_coe _ u

theorem toLp_coe_tmul [CompleteSpace X] (f : Lp 𝕜 p μ) (x : X) :
    toLp 𝕜 p μ X (⟨f ⊗ₜ[𝕜] x⟩ : DeltaPTensor 𝕜 p μ X) = smulConst f x := by simp
end CompletedDeltaPTensor

/-! ### Isometric Equivalence `L^p(μ) ⊗^{Δ_p} L^p(ν) ≃ₗᵢ[𝕜] L^p(μ × ν)` -/

section ProductBilinear

variable {𝕜 α β : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {p : ℝ≥0∞} {μ : Measure α} {ν : Measure β} [Fact (1 ≤ p)] [SFinite ν]

private lemma enorm_Lp_rpow_toReal {γ E : Type*} [MeasurableSpace γ] [NormedAddCommGroup E]
    {q : ℝ≥0∞} {ρ : Measure γ} (hq₀ : q ≠ 0) (hq_top : q ≠ ∞) {f : Lp E q ρ}
    {g : γ → E} (hfg : ⇑f =ᵐ[ρ] g) (hg : AEStronglyMeasurable g ρ) :
    ‖f‖ₑ ^ q.toReal = ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂ρ := by
  rw [_root_.MeasureTheory.Lp.eNorm_def, eLpNorm_congr_ae hfg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hq_top hg,
    ← ENNReal.rpow_mul, one_div_mul_cancel (ENNReal.toReal_pos hq₀ hq_top).ne', ENNReal.rpow_one]

/-- Product-measure `eLpNorm` identity `eLpNorm (q ↦ f q.1 * g q.2) p (μ.prod ν) =
eLpNorm f p μ * eLpNorm g p ν` for `1 ≤ p < ∞`. -/
theorem eLpNorm_prod_mul (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    eLpNorm (fun q : α × β ↦ f q.1 * g q.2) p (μ.prod ν) = eLpNorm f p μ * eLpNorm g p ν := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hF_meas : AEStronglyMeasurable (fun q : α × β ↦ f q.1 * g q.2) (μ.prod ν) :=
    (((_root_.MeasureTheory.Lp.stronglyMeasurable f).comp_measurable measurable_fst).mul
      ((_root_.MeasureTheory.Lp.stronglyMeasurable g).comp_measurable
        measurable_snd)).aestronglyMeasurable
  have h_eq : (fun q : α × β ↦ ‖f q.1 * g q.2‖ₑ ^ p.toReal) =
      fun q ↦ (‖f q.1‖ₑ ^ p.toReal) * (‖g q.2‖ₑ ^ p.toReal) := by
    ext q; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_pos hp₀ hp_top).le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hF_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (_root_.MeasureTheory.Lp.aestronglyMeasurable f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (_root_.MeasureTheory.Lp.aestronglyMeasurable g), h_eq,
    lintegral_prod_mul
      ((_root_.MeasureTheory.Lp.stronglyMeasurable f).eNorm.aemeasurable.pow_const p.toReal)
      ((_root_.MeasureTheory.Lp.stronglyMeasurable g).eNorm.aemeasurable.pow_const p.toReal),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- Membership in `ℒᵖ(μ × ν)` of `(s, t) ↦ f s * g t` for `1 ≤ p < ∞`. -/
theorem memLp_prod_mul (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    MemLp (fun q : α × β ↦ f q.1 * g q.2) p (μ.prod ν) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hp₀, eLpNorm_prod_mul hp_top f g]
  exact ENNReal.mul_lt_top (_root_.MeasureTheory.Lp.eLpNorm_lt_top f)
    (_root_.MeasureTheory.Lp.eLpNorm_lt_top g)

variable (𝕜 p μ ν) in
/-- Bilinear map sending `(f, g) : Lp 𝕜 p μ × Lp 𝕜 p ν` to `(s, t) ↦ f s * g t` in
`Lp 𝕜 p (μ.prod ν)`. -/
noncomputable def prodMulBil (hp_top : p ≠ ∞) :
    Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 p ν →ₗ[𝕜] Lp 𝕜 p (μ.prod ν) :=
  LinearMap.mk₂ 𝕜 (fun f g ↦ (memLp_prod_mul hp_top f g).toLp (fun q ↦ f q.1 * g q.2))
    (fun f₁ f₂ g ↦ by
      ext1; filter_upwards [MemLp.coeFn_toLp (memLp_prod_mul hp_top (f₁ + f₂) g),
        MemLp.coeFn_toLp (memLp_prod_mul hp_top f₁ g),
        MemLp.coeFn_toLp (memLp_prod_mul hp_top f₂ g),
        _root_.MeasureTheory.Lp.coeFn_add ((memLp_prod_mul hp_top f₁ g).toLp _)
          ((memLp_prod_mul hp_top f₂ g).toLp _),
        Measure.quasiMeasurePreserving_fst.ae_eq_comp
          (_root_.MeasureTheory.Lp.coeFn_add f₁ f₂)] with _ h₁ h₂ h₃ h₄ h₅
      dsimp only [Function.comp_apply, Pi.add_apply] at h₅
      rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, add_mul])
    (fun c f g ↦ by
      ext1; filter_upwards [MemLp.coeFn_toLp (memLp_prod_mul hp_top (c • f) g),
        MemLp.coeFn_toLp (memLp_prod_mul hp_top f g),
        _root_.MeasureTheory.Lp.coeFn_smul c ((memLp_prod_mul hp_top f g).toLp _),
        Measure.quasiMeasurePreserving_fst.ae_eq_comp
          (_root_.MeasureTheory.Lp.coeFn_smul c f)] with _ h₁ h₂ h₃ h₄
      dsimp only [Function.comp_apply, Pi.smul_apply] at h₄
      rw [h₁, h₃, Pi.smul_apply, h₂, h₄, smul_eq_mul, smul_eq_mul, mul_assoc])
    (fun f g₁ g₂ ↦ by
      ext1; filter_upwards [MemLp.coeFn_toLp (memLp_prod_mul hp_top f (g₁ + g₂)),
        MemLp.coeFn_toLp (memLp_prod_mul hp_top f g₁),
        MemLp.coeFn_toLp (memLp_prod_mul hp_top f g₂),
        _root_.MeasureTheory.Lp.coeFn_add ((memLp_prod_mul hp_top f g₁).toLp _)
          ((memLp_prod_mul hp_top f g₂).toLp _),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp
          (_root_.MeasureTheory.Lp.coeFn_add g₁ g₂)] with _ h₁ h₂ h₃ h₄ h₅
      dsimp only [Function.comp_apply, Pi.add_apply] at h₅
      rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, mul_add])
    (fun c f g ↦ by
      ext1; filter_upwards [MemLp.coeFn_toLp (memLp_prod_mul hp_top f (c • g)),
        MemLp.coeFn_toLp (memLp_prod_mul hp_top f g),
        _root_.MeasureTheory.Lp.coeFn_smul c ((memLp_prod_mul hp_top f g).toLp _),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp
          (_root_.MeasureTheory.Lp.coeFn_smul c g)] with _ h₁ h₂ h₃ h₄
      dsimp only [Function.comp_apply, Pi.smul_apply] at h₄
      rw [h₁, h₃, Pi.smul_apply, h₂, h₄, smul_eq_mul, smul_eq_mul, mul_left_comm])

theorem prodMulBil_apply (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    prodMulBil 𝕜 p μ ν hp_top f g = (memLp_prod_mul hp_top f g).toLp (fun q ↦ f q.1 * g q.2) := by
  rfl

theorem coeFn_prodMulBil (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    ⇑(prodMulBil 𝕜 p μ ν hp_top f g) =ᵐ[μ.prod ν] fun q ↦ f q.1 * g q.2 :=
  MemLp.coeFn_toLp (memLp_prod_mul hp_top f g)

@[simp] theorem norm_prodMulBil (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    ‖prodMulBil 𝕜 p μ ν hp_top f g‖ = ‖f‖ * ‖g‖ := by
  rw [_root_.MeasureTheory.Lp.norm_def, eLpNorm_congr_ae (coeFn_prodMulBil hp_top f g),
    eLpNorm_prod_mul hp_top f g, ENNReal.toReal_mul, _root_.MeasureTheory.Lp.norm_def,
    _root_.MeasureTheory.Lp.norm_def]

private lemma prodMulBil_indicatorConstLp_one (hp_top : p ≠ ∞) {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) :
    prodMulBil 𝕜 p μ ν hp_top (indicatorConstLp p hs hμs (1 : 𝕜))
        (indicatorConstLp p ht hνt (1 : 𝕜)) =
      indicatorConstLp p (hs.prod ht)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμs hνt) (1 : 𝕜) := by
  ext1; refine (coeFn_prodMulBil hp_top _ _).trans (.trans ?_ indicatorConstLp_coeFn.symm)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (indicatorConstLp_coeFn (p := p) (μ := μ) (hs := hs) (hμs := hμs) (c := (1 : 𝕜))),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (indicatorConstLp_coeFn (p := p) (μ := ν) (hs := ht) (hμs := hνt) (c := (1 : 𝕜)))]
    with q hq1 hq2
  dsimp only [Function.comp_apply] at hq1 hq2; rw [hq1, hq2]
  by_cases h1 : q.1 ∈ s <;> by_cases h2 : q.2 ∈ t <;> simp [Set.mem_prod, h1, h2]

variable (𝕜 p μ ν) in
/-- Canonical `𝕜`-linear lift `Lp 𝕜 p μ ⊗[𝕜] Lp 𝕜 p ν →ₗ[𝕜] Lp 𝕜 p (μ.prod ν)`. -/
noncomputable def prodTensorMap (hp_top : p ≠ ∞) :
    Lp 𝕜 p μ ⊗[𝕜] Lp 𝕜 p ν →ₗ[𝕜] Lp 𝕜 p (μ.prod ν) :=
  TensorProduct.lift (prodMulBil 𝕜 p μ ν hp_top)

theorem prodTensorMap_def (hp_top : p ≠ ∞) :
    prodTensorMap 𝕜 p μ ν hp_top = TensorProduct.lift (prodMulBil 𝕜 p μ ν hp_top) := by rfl

@[simp, grind =] theorem prodTensorMap_tmul (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    prodTensorMap 𝕜 p μ ν hp_top (f ⊗ₜ[𝕜] g) = prodMulBil 𝕜 p μ ν hp_top f g := by rfl

/-- The lift `prodTensorMap` is isometric with respect to `deltaPSeminorm`. -/
theorem norm_prodTensorMap (hp_top : p ≠ ∞) (u : Lp 𝕜 p μ ⊗[𝕜] Lp 𝕜 p ν) :
    ‖prodTensorMap 𝕜 p μ ν hp_top u‖ = deltaPSeminorm 𝕜 p μ (Lp 𝕜 p ν) u := by
  obtain ⟨n, f, g, rfl⟩ := TensorProduct.exists_sum_tmul_eq u
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  let F : α × β → 𝕜 := fun q ↦ ∑ i, f i q.1 * g i q.2
  have hF : StronglyMeasurable F := Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    ((_root_.MeasureTheory.Lp.stronglyMeasurable (f i)).comp_measurable measurable_fst).mul
      ((_root_.MeasureTheory.Lp.stronglyMeasurable (g i)).comp_measurable measurable_snd)
  have h_lhs : ‖prodTensorMap 𝕜 p μ ν hp_top (∑ i, f i ⊗ₜ[𝕜] g i)‖ₑ ^ p.toReal =
      ∫⁻ s, ∫⁻ t, ‖∑ i, f i s * g i t‖ₑ ^ p.toReal ∂ν ∂μ := by
    have hae : ⇑(prodTensorMap 𝕜 p μ ν hp_top (∑ i, f i ⊗ₜ[𝕜] g i)) =ᵐ[μ.prod ν] F := by
      filter_upwards [_root_.MeasureTheory.Lp.coeFn_fun_finsetSum _
          (fun i ↦ prodMulBil 𝕜 p μ ν hp_top (f i) (g i)),
        ae_all_iff.2 fun i ↦ coeFn_prodMulBil hp_top (f i) (g i)] with q hq hqc
      simpa [prodTensorMap, F, hqc] using hq
    rw [enorm_Lp_rpow_toReal hp₀ hp_top hae hF.aestronglyMeasurable]
    exact lintegral_prod _ (hF.eNorm.aemeasurable.pow_const p.toReal)
  let G : α → Lp 𝕜 p ν := fun s ↦ ∑ i, f i s • g i
  have h_rhs : ‖bochnerTensorMap 𝕜 p μ (Lp 𝕜 p ν) (∑ i, f i ⊗ₜ[𝕜] g i)‖ₑ ^ p.toReal =
      ∫⁻ s, ∫⁻ t, ‖∑ i, f i s * g i t‖ₑ ^ p.toReal ∂ν ∂μ := by
    have hae : ⇑(bochnerTensorMap 𝕜 p μ (Lp 𝕜 p ν) (∑ i, f i ⊗ₜ[𝕜] g i)) =ᵐ[μ] G := by
      filter_upwards [_root_.MeasureTheory.Lp.coeFn_fun_finsetSum _
          (fun i ↦ smulConst (f i) (g i)),
        ae_all_iff.2 fun i ↦ coeFn_smulConst (f i) (g i)] with s hs hsc
      simpa [bochnerTensorMap, G, hsc] using hs
    have hmem : ∀ s, MemLp (fun t ↦ ∑ i, f i s * g i t) p ν := fun s ↦
      memLp_finsetSum _ fun i _ ↦ (_root_.MeasureTheory.Lp.memLp (g i)).const_mul (f i s)
    have hG : ∀ s, G s = (hmem s).toLp (fun t ↦ ∑ i, f i s * g i t) := fun s ↦ by
      ext1; filter_upwards [_root_.MeasureTheory.Lp.coeFn_fun_finsetSum _ (fun i ↦ f i s • g i),
        ae_all_iff.2 fun i ↦ _root_.MeasureTheory.Lp.coeFn_smul (f i s) (g i),
        MemLp.coeFn_toLp (hmem s)] with t ht hst hto
      dsimp only [G]; rw [ht, hto]; exact Finset.sum_congr rfl fun i _ ↦ hst i
    rw [enorm_Lp_rpow_toReal hp₀ hp_top hae
      ((_root_.MeasureTheory.Lp.aestronglyMeasurable _).congr hae)]
    refine lintegral_congr fun s ↦ ?_
    rw [← enorm_Lp_rpow_toReal hp₀ hp_top (MemLp.coeFn_toLp (hmem s))
      (hmem s).aestronglyMeasurable, hG s]
  have h_enorm : ‖prodTensorMap 𝕜 p μ ν hp_top (∑ i, f i ⊗ₜ[𝕜] g i)‖ₑ =
      ‖bochnerTensorMap 𝕜 p μ (Lp 𝕜 p ν) (∑ i, f i ⊗ₜ[𝕜] g i)‖ₑ := by
    rw [← ENNReal.rpow_one ‖prodTensorMap 𝕜 p μ ν hp_top _‖ₑ,
      ← ENNReal.rpow_one ‖bochnerTensorMap 𝕜 p μ (Lp 𝕜 p ν) _‖ₑ,
      ← mul_one_div_cancel hp_pos.ne', ENNReal.rpow_mul, ENNReal.rpow_mul, h_lhs, h_rhs]
  simpa [deltaPSeminorm_apply, ← toReal_eNorm] using congrArg ENNReal.toReal h_enorm

variable (𝕜 p μ ν) in
/-- Linear isometric embedding `DeltaPTensor 𝕜 p μ (Lp 𝕜 p ν) →ₗᵢ[𝕜] Lp 𝕜 p (μ.prod ν)`. -/
noncomputable def DeltaPTensor.prodLp (hp_top : p ≠ ∞) :
    DeltaPTensor 𝕜 p μ (Lp 𝕜 p ν) →ₗᵢ[𝕜] Lp 𝕜 p (μ.prod ν) where
  __ := prodTensorMap 𝕜 p μ ν hp_top ∘ₗ (DeltaPTensor.linearEquiv 𝕜 p μ (Lp 𝕜 p ν)).toLinearMap
  norm_map' u := norm_prodTensorMap hp_top u.toTensorProduct

theorem DeltaPTensor.prodLp_apply (hp_top : p ≠ ∞) (u : DeltaPTensor 𝕜 p μ (Lp 𝕜 p ν)) :
    DeltaPTensor.prodLp 𝕜 p μ ν hp_top u = prodTensorMap 𝕜 p μ ν hp_top u.toTensorProduct := by rfl

@[simp] theorem DeltaPTensor.prodLp_mk_tmul (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    DeltaPTensor.prodLp 𝕜 p μ ν hp_top ⟨f ⊗ₜ[𝕜] g⟩ = prodMulBil 𝕜 p μ ν hp_top f g := by rfl
end ProductBilinear

section TendstoUnion
variable {𝕜 α β : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {p : ℝ≥0∞} {μ : Measure α} {ν : Measure β} [Fact (1 ≤ p)]
private lemma indicatorConstLp_iUnion_mem_of_monotone (hp_top : p ≠ ∞)
    {S : Submodule 𝕜 (Lp 𝕜 p (μ.prod ν))} (hS_closed : IsClosed (S : Set (Lp 𝕜 p (μ.prod ν))))
    {T : ℕ → Set (α × β)} (hT_mono : Monotone T) (hT_meas : ∀ n, MeasurableSet (T n))
    {U : Set (α × β)} (hU_meas : MeasurableSet U) (hT_union : ⋃ n, T n = U)
    (hU_fin : (μ.prod ν) U ≠ ∞) (hT_mem : ∀ n, indicatorConstLp p (hT_meas n)
      ((measure_mono (hT_union ▸ Set.subset_iUnion T n)).trans_lt hU_fin.lt_top).ne
      (1 : 𝕜) ∈ S) : indicatorConstLp p hU_meas hU_fin (1 : 𝕜) ∈ S := by
  have hT_fin : (μ.prod ν) (⋃ n, T n) ≠ ∞ := by rwa [hT_union]
  have hD_inter : ⋂ n, ((⋃ k, T k) \ T n) = ∅ := by
    ext q; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Set.mem_empty_iff_false,
      iff_false]; rintro h; obtain ⟨n, hn⟩ := (h 0).1; exact (h n).2 hn
  have hlim := _root_.MeasureTheory.tendsto_measure_iInter_atTop
    (fun n ↦ ((MeasurableSet.iUnion hT_meas).diff (hT_meas n)).nullMeasurableSet)
    (fun _ _ hmn ↦ Set.sdiff_subset_sdiff_right (hT_mono hmn))
    ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hT_fin.lt_top).ne⟩
  rw [hD_inter, measure_empty] at hlim
  have htend := tendsto_indicatorConstLp_set hp_top (c := (1 : 𝕜))
    (hs := MeasurableSet.iUnion hT_meas) (hμs := hT_fin) (ht := hT_meas)
    (hμt := fun n ↦ ((measure_mono (Set.subset_iUnion T n)).trans_lt hT_fin.lt_top).ne)
    (hlim.congr fun n ↦ congrArg (μ.prod ν) (symmDiff_of_le (Set.subset_iUnion T n)).symm)
  rw [show indicatorConstLp p hU_meas hU_fin (1 : 𝕜) =
      indicatorConstLp p (MeasurableSet.iUnion hT_meas) hT_fin (1 : 𝕜) by
    congr 1; exact hT_union.symm]
  exact hS_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hT_mem)
end TendstoUnion

section ProductEquiv
variable (𝕜 : Type*) {α β : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  (p : ℝ≥0∞) (μ : Measure α) (ν : Measure β) [Fact (1 ≤ p)] [SigmaFinite μ] [SigmaFinite ν]
private lemma prod_inter_rect_ne_top (N : ℕ) (r : Set (α × β)) :
    (μ.prod ν) (r ∩ (spanningSets μ N ×ˢ spanningSets ν N)) ≠ ∞ := by
  have hfin : (μ.prod ν) (spanningSets μ N ×ˢ spanningSets ν N) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_spanningSets_lt_top μ N) (measure_spanningSets_lt_top ν N)
  exact ((measure_mono Set.inter_subset_right).trans_lt hfin).ne

private lemma indicatorConstLp_inter_rect_mem (hp_top : p ≠ ∞) (N : ℕ) {t : Set (α × β)}
    (ht : MeasurableSet t) :
    indicatorConstLp p (ht.inter ((measurableSet_spanningSets μ N).prod
        (measurableSet_spanningSets ν N))) (prod_inter_rect_ne_top μ ν N t) (1 : 𝕜) ∈
      (LinearMap.range (prodTensorMap 𝕜 p μ ν hp_top)).topologicalClosure := by
  let R₀ := LinearMap.range (prodTensorMap 𝕜 p μ ν hp_top); let S := R₀.topologicalClosure
  let A := spanningSets μ N; let B := spanningSets ν N
  have hA := measurableSet_spanningSets μ N; have hB := measurableSet_spanningSets ν N
  have hμA := measure_spanningSets_lt_top μ N; have hνB := measure_spanningSets_lt_top ν N
  have hR : MeasurableSet (A ×ˢ B) := hA.prod hB
  have hμνR : (μ.prod ν) (A ×ˢ B) ≠ ∞ := by
    simpa only [Set.univ_inter] using prod_inter_rect_ne_top μ ν N Set.univ
  have hR_mem : indicatorConstLp p hR hμνR (1 : 𝕜) ∈ S := Submodule.le_topologicalClosure _
    ⟨indicatorConstLp p hA hμA.ne 1 ⊗ₜ[𝕜] indicatorConstLp p hB hνB.ne 1,
      prodMulBil_indicatorConstLp_one hp_top hA hB hμA.ne hνB.ne⟩
  induction t, ht using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => simpa only [Set.empty_inter, indicatorConstLp_empty] using S.zero_mem
  | basic t ht_mem =>
    rcases ht_mem with ⟨u, hu, v, hv, rfl⟩
    have hu' := hu.inter hA; have hv' := hv.inter hB
    have hμu' : μ (u ∩ A) ≠ ∞ := ((measure_mono Set.inter_subset_right).trans_lt hμA).ne
    have hνv' : ν (v ∩ B) ≠ ∞ := ((measure_mono Set.inter_subset_right).trans_lt hνB).ne
    rw [show indicatorConstLp p ((hu.prod hv).inter hR) (prod_inter_rect_ne_top μ ν N _) (1 : 𝕜) =
        indicatorConstLp p (hu'.prod hv')
          (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hμu' hνv') (1 : 𝕜) by
      congr 1; exact Set.prod_inter_prod,
      ← prodMulBil_indicatorConstLp_one hp_top hu' hv' hμu' hνv']
    exact Submodule.le_topologicalClosure _
      ⟨indicatorConstLp p hu' hμu' 1 ⊗ₜ[𝕜] indicatorConstLp p hv' hνv' 1, rfl⟩
  | compl t ht ih =>
    have hdisj : Disjoint (t ∩ (A ×ˢ B)) (tᶜ ∩ (A ×ˢ B)) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1 h1.1
    have h_add := indicatorConstLp_disjoint_union (p := p) (ht.inter hR) (ht.compl.inter hR)
      (prod_inter_rect_ne_top μ ν N t) (prod_inter_rect_ne_top μ ν N tᶜ) hdisj (1 : 𝕜)
    rw [eq_sub_of_add_eq' (show indicatorConstLp p (ht.inter hR)
        (prod_inter_rect_ne_top μ ν N t) 1 +
        indicatorConstLp p (ht.compl.inter hR) (prod_inter_rect_ne_top μ ν N tᶜ) 1 =
        indicatorConstLp p hR hμνR (1 : 𝕜) by
      rw [← h_add]; congr 1; ext q; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto)]
    exact S.sub_mem hR_mem ih
  | iUnion f hf_disj hf_meas ih =>
    let T : ℕ → Set (α × β) := fun n ↦ (⋃ k ∈ Finset.range n, f k) ∩ (A ×ˢ B)
    have hT_meas : ∀ n, MeasurableSet (T n) := fun n ↦
      (Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hf_meas k).inter hR
    have hT_mono : Monotone T := fun _ _ hmn _ hq ↦ by
      simp only [T, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range] at hq ⊢
      rcases hq.1 with ⟨k, hk, hfk⟩; exact ⟨⟨k, lt_of_lt_of_le hk hmn, hfk⟩, hq.2⟩
    have hT_union : ⋃ n, T n = (⋃ k, f k) ∩ (A ×ˢ B) := by
      ext q; simp only [T, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
      exact ⟨by rintro ⟨_, ⟨k, _, hfk⟩, hqR⟩; exact ⟨⟨k, hfk⟩, hqR⟩,
        by rintro ⟨⟨k, hfk⟩, hqR⟩; exact ⟨k + 1, ⟨k, Nat.lt_succ_self k, hfk⟩, hqR⟩⟩
    refine indicatorConstLp_iUnion_mem_of_monotone hp_top R₀.isClosed_topologicalClosure hT_mono
      hT_meas ((MeasurableSet.iUnion hf_meas).inter hR) hT_union
      (prod_inter_rect_ne_top μ ν N _) fun n ↦ ?_
    induction n with
    | zero => simp [T]
    | succ n ihn =>
      have hdisj_n : Disjoint (T n) (f n ∩ (A ×ˢ B)) := Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [T, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range] at h1
        rcases h1.1 with ⟨k, hk, hfk⟩; exact (hf_disj hk.ne).le_bot ⟨hfk, h2.1⟩
      have hunion_n : T n ∪ (f n ∩ (A ×ˢ B)) = T (n + 1) := by
        ext q; simp only [T, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range,
          Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun h ↦ h.elim (fun ⟨⟨k, hk, h⟩, hR⟩ ↦ ⟨⟨k, .inl hk, h⟩, hR⟩)
            (fun ⟨h, hR⟩ ↦ ⟨⟨n, .inr rfl, h⟩, hR⟩),
          fun ⟨⟨k, hk, h⟩, hR⟩ ↦ hk.elim (fun hlt ↦ .inl ⟨⟨k, hlt, h⟩, hR⟩)
            (fun heq ↦ .inr ⟨heq ▸ h, hR⟩)⟩
      have h_add := indicatorConstLp_disjoint_union (p := p) (hT_meas n) ((hf_meas n).inter hR)
        (prod_inter_rect_ne_top μ ν N _) (prod_inter_rect_ne_top μ ν N (f n)) hdisj_n (1 : 𝕜)
      rw [show indicatorConstLp p (hT_meas (n + 1)) (prod_inter_rect_ne_top μ ν N _) (1 : 𝕜) =
          indicatorConstLp p (hT_meas n) (prod_inter_rect_ne_top μ ν N _) 1 +
          indicatorConstLp p ((hf_meas n).inter hR) (prod_inter_rect_ne_top μ ν N (f n)) 1 by
        rw [← h_add]; congr 1; exact hunion_n.symm]
      exact S.add_mem ihn (ih n)

/-- The Bochner tensor map `prodTensorMap 𝕜 p μ ν hp_top` has dense range in `Lp 𝕜 p (μ.prod ν)`
for `1 ≤ p < ∞` and `σ`-finite measures `μ` and `ν`. -/
theorem denseRange_prodTensorMap (hp_top : p ≠ ∞) : DenseRange (prodTensorMap 𝕜 p μ ν hp_top) := by
  let T := LinearMap.range (prodTensorMap 𝕜 p μ ν hp_top); let S := T.topologicalClosure
  have h_mem : ∀ h : Lp 𝕜 p (μ.prod ν), h ∈ S := by
    refine _root_.MeasureTheory.Lp.induction hp_top (fun h ↦ h ∈ S) ?_ ?_
      T.isClosed_topologicalClosure
    · intro c s hs hμνs
      have h_smul : (_root_.MeasureTheory.Lp.simpleFunc.indicatorConst p hs hμνs.ne c :
          Lp 𝕜 p (μ.prod ν)) = c • indicatorConstLp p hs hμνs.ne (1 : 𝕜) := by
        rw [_root_.MeasureTheory.Lp.simpleFunc.coe_indicatorConst, indicatorConstLp,
          indicatorConstLp, ← MemLp.toLp_const_smul]
        congr 1; ext q; by_cases hqs : q ∈ s <;> simp [hqs]
      rw [h_smul]; refine S.smul_mem c ?_
      let U : ℕ → Set (α × β) := fun N ↦ s ∩ (spanningSets μ N ×ˢ spanningSets ν N)
      have hU_mono : Monotone U := fun _ _ hmn _ hq ↦
        ⟨hq.1, spanningSets_mono hmn hq.2.1, spanningSets_mono hmn hq.2.2⟩
      have hU_union : ⋃ N, U N = s := by
        ext q; simp only [U, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod]
        refine ⟨fun ⟨_, hqs, _⟩ ↦ hqs, fun hqs ↦ ?_⟩
        obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.1 (iUnion_spanningSets μ) q.1
        obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.1 (iUnion_spanningSets ν) q.2
        exact ⟨max i j, hqs, spanningSets_mono (le_max_left i j) hi,
          spanningSets_mono (le_max_right i j) hj⟩
      exact indicatorConstLp_iUnion_mem_of_monotone hp_top T.isClosed_topologicalClosure hU_mono
        (fun N ↦ hs.inter ((measurableSet_spanningSets μ N).prod (measurableSet_spanningSets ν N)))
        hs hU_union hμνs.ne fun N ↦ indicatorConstLp_inter_rect_mem 𝕜 p μ ν hp_top N hs
    · intro f g _ _ _ hf hg; exact S.add_mem hf hg
  rw [DenseRange, dense_iff_closure_eq, ← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
  exact Set.eq_univ_iff_forall.2 h_mem

theorem DeltaPTensor.denseRange_prodLp (hp_top : p ≠ ∞) :
    DenseRange (DeltaPTensor.prodLp 𝕜 p μ ν hp_top) := by
  have hrange : Set.range (DeltaPTensor.prodLp 𝕜 p μ ν hp_top) =
      Set.range (prodTensorMap 𝕜 p μ ν hp_top) := by
    ext y; simp only [Set.mem_range, DeltaPTensor.prodLp_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.toTensorProduct, hu⟩, fun ⟨u, hu⟩ ↦ ⟨⟨u⟩, hu⟩⟩
  rw [DenseRange, hrange]; exact denseRange_prodTensorMap 𝕜 p μ ν hp_top

/-- **Defant–Floret §7.2**: for `1 ≤ p < ∞` and `σ`-finite measures `μ`, `ν`, the completed Bochner
tensor product `L^p(μ) ⊗^{Δ_p} L^p(ν)` is linearly isometrically equivalent to `L^p(μ × ν)`. -/
noncomputable def CompletedDeltaPTensor.prodLpEquiv (hp_top : p ≠ ∞) :
    CompletedDeltaPTensor 𝕜 p μ (Lp 𝕜 p ν) ≃ₗᵢ[𝕜] Lp 𝕜 p (μ.prod ν) :=
  let f : DeltaPTensor 𝕜 p μ (Lp 𝕜 p ν) →ₗᵢ[𝕜] Lp 𝕜 p (μ.prod ν) :=
    DeltaPTensor.prodLp 𝕜 p μ ν hp_top
  let g : CompletedDeltaPTensor 𝕜 p μ (Lp 𝕜 p ν) →ₗᵢ[𝕜] Lp 𝕜 p (μ.prod ν) := f.fromCompletion
  have hg_dense : DenseRange g := (DeltaPTensor.denseRange_prodLp 𝕜 p μ ν hp_top).mono
    (by rintro _ ⟨u, rfl⟩; exact ⟨u, LinearIsometry.fromCompletion_apply_coe f u⟩)
  have hg_surj : Function.Surjective g := by
    rw [← Set.range_eq_univ, ← g.isometry.isUniformInducing.isComplete_range.isClosed.closure_eq,
      hg_dense.closure_eq]
  LinearIsometryEquiv.ofSurjective g hg_surj

@[simp] theorem CompletedDeltaPTensor.prodLpEquiv_coe (hp_top : p ≠ ∞)
    (u : DeltaPTensor 𝕜 p μ (Lp 𝕜 p ν)) :
    CompletedDeltaPTensor.prodLpEquiv 𝕜 p μ ν hp_top u = DeltaPTensor.prodLp 𝕜 p μ ν hp_top u :=
  LinearIsometry.fromCompletion_apply_coe _ u

theorem CompletedDeltaPTensor.prodLpEquiv_coe_tmul (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    CompletedDeltaPTensor.prodLpEquiv 𝕜 p μ ν hp_top
        (⟨f ⊗ₜ[𝕜] g⟩ : DeltaPTensor 𝕜 p μ (Lp 𝕜 p ν)) = prodMulBil 𝕜 p μ ν hp_top f g := by simp

@[simp] theorem CompletedDeltaPTensor.prodLpEquiv_symm_prodMulBil (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p μ) (g : Lp 𝕜 p ν) :
    (CompletedDeltaPTensor.prodLpEquiv 𝕜 p μ ν hp_top).symm (prodMulBil 𝕜 p μ ν hp_top f g) =
      (⟨f ⊗ₜ[𝕜] g⟩ : DeltaPTensor 𝕜 p μ (Lp 𝕜 p ν)) :=
  (CompletedDeltaPTensor.prodLpEquiv 𝕜 p μ ν hp_top).symm_apply_eq.2
    (CompletedDeltaPTensor.prodLpEquiv_coe_tmul 𝕜 p μ ν hp_top f g).symm
end ProductEquiv

/-! ### Concrete `[Nontrivial]` Witness on Counting Measure over `Fin 2` -/
section FinTwoWitness
/-- Concrete `[Nontrivial]` witness on counting measure over `Fin 2`: `DeltaPTensor`,
`CompletedDeltaPTensor`, and `Lp ℝ 2 (count.prod count)` are nontrivial, a pure indicator tensor
has `Δ_2` norm `1`, and `e₀ ⊗ₜ e₀ + e₁ ⊗ₜ e₁` has `Δ_2` norm `√2`. -/
theorem exists_nontrivial_deltaPTensor_count_finTwo :
    let μ₂ : Measure (Fin 2) := Measure.count
    Nontrivial (DeltaPTensor ℝ 2 μ₂ (Lp ℝ 2 μ₂)) ∧
      Nontrivial (CompletedDeltaPTensor ℝ 2 μ₂ (Lp ℝ 2 μ₂)) ∧
      Nontrivial (Lp ℝ 2 (μ₂.prod μ₂)) ∧
      ∃ (e₀ e₁ : Lp ℝ 2 μ₂),
        ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ deltaPSeminorm ℝ 2 μ₂ (Lp ℝ 2 μ₂) (e₀ ⊗ₜ[ℝ] e₀) = 1 ∧
        deltaPSeminorm ℝ 2 μ₂ (Lp ℝ 2 μ₂) (e₀ ⊗ₜ[ℝ] e₀ + e₁ ⊗ₜ[ℝ] e₁) = Real.sqrt 2 ∧
        CompletedDeltaPTensor.prodLpEquiv ℝ 2 μ₂ μ₂ (by norm_num)
          (⟨e₀ ⊗ₜ[ℝ] e₀⟩ : DeltaPTensor ℝ 2 μ₂ (Lp ℝ 2 μ₂)) =
          prodMulBil ℝ 2 μ₂ μ₂ (by norm_num) e₀ e₀ := by
  let μ₂ : Measure (Fin 2) := Measure.count
  let e : Fin 2 → Lp ℝ 2 μ₂ := fun i ↦
    indicatorConstLp 2 (MeasurableSet.singleton i) (by simp [μ₂]) (1 : ℝ)
  have he : ∀ i : Fin 2, ‖e i‖ = 1 := fun i ↦ by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp [μ₂]
  have hnt_delta : Nontrivial (DeltaPTensor ℝ 2 μ₂ (Lp ℝ 2 μ₂)) := by
    refine ⟨⟨e 0 ⊗ₜ[ℝ] e 0⟩, 0, fun h ↦ ?_⟩
    have h0 := congrArg (fun u ↦ deltaPSeminorm ℝ 2 μ₂ (Lp ℝ 2 μ₂) u.toTensorProduct) h
    simp [he 0] at h0
  have hnt_compl : Nontrivial (CompletedDeltaPTensor ℝ 2 μ₂ (Lp ℝ 2 μ₂)) := by
    refine ⟨(⟨e 0 ⊗ₜ[ℝ] e 0⟩ : DeltaPTensor ℝ 2 μ₂ (Lp ℝ 2 μ₂)), 0, fun h ↦ ?_⟩
    have h0 := congrArg norm h
    rw [UniformSpace.Completion.norm_coe, DeltaPTensor.norm_mk_tmul, he 0, mul_one,
      _root_.norm_zero] at h0
    norm_num at h0
  have hnt_prod : Nontrivial (Lp ℝ 2 (μ₂.prod μ₂)) := by
    refine ⟨prodMulBil ℝ 2 μ₂ μ₂ (by norm_num) (e 0) (e 0), 0, fun h ↦ ?_⟩
    have h0 := congrArg norm h
    rw [norm_prodMulBil, he 0, mul_one, _root_.norm_zero] at h0; norm_num at h0
  have hdisj : Disjoint ({(0 : Fin 2)} ×ˢ {(0 : Fin 2)}) ({(1 : Fin 2)} ×ˢ {(1 : Fin 2)}) := by
    rw [Set.disjoint_left]; rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨hb, _⟩; simp_all
  have h_diag :
      deltaPSeminorm ℝ 2 μ₂ (Lp ℝ 2 μ₂) (e 0 ⊗ₜ[ℝ] e 0 + e 1 ⊗ₜ[ℝ] e 1) = Real.sqrt 2 := by
    have h2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    rw [← norm_prodTensorMap h2, map_add, prodTensorMap_tmul, prodTensorMap_tmul,
      prodMulBil_indicatorConstLp_one h2 (MeasurableSet.singleton 0) (MeasurableSet.singleton 0)
        (by simp [μ₂]) (by simp [μ₂]),
      prodMulBil_indicatorConstLp_one h2 (MeasurableSet.singleton 1) (MeasurableSet.singleton 1)
        (by simp [μ₂]) (by simp [μ₂]),
      ← indicatorConstLp_disjoint_union ((MeasurableSet.singleton 0).prod (.singleton 0))
        ((MeasurableSet.singleton 1).prod (.singleton 1)) _ _ hdisj 1,
      norm_indicatorConstLp (by norm_num) h2, measureReal_def,
      measure_union hdisj ((MeasurableSet.singleton 1).prod (.singleton 1)),
      Measure.prod_prod, Measure.prod_prod]
    simp [μ₂, one_add_one_eq_two, Real.sqrt_eq_rpow]
  exact ⟨hnt_delta, hnt_compl, hnt_prod, e 0, e 1, he 0, he 1, by simp [he 0], h_diag,
    CompletedDeltaPTensor.prodLpEquiv_coe_tmul ℝ 2 μ₂ μ₂ (by norm_num) (e 0) (e 0)⟩
end FinTwoWitness
end Lp
end MeasureTheory
end PaperLib
