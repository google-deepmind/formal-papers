module

public import PaperLib.Analysis.Calculus.CompactSmoothMap.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.TaylorInverse
import TauCeti.Topology.Homeomorph.Family

/-!
# Self-Diffeomorphism Topological Groups on Compact Sets

This module develops the theory of $C^m$ and $C^\infty$ self-diffeomorphism groups
`LocallyConvex.CompactDiffeomorph m Ω` (and
`LocallyConvex.CompactSmoothDiffeomorph Ω := LocallyConvex.CompactDiffeomorph (⊤ : ℕ∞) Ω`)
on compact subsets `Ω` of a real Banach space `E` satisfying `UniqueDiffOn ℝ Ω`.

## Main declarations

* Bundled self-diffeomorphism group and global displacement map:
  * `LocallyConvex.CompactDiffeomorph`, `LocallyConvex.CompactSmoothDiffeomorph`: bundled `C^m`
    and `C^∞` self-diffeomorphisms of a subset `Ω ⊆ E`.
  * `LocallyConvex.CompactDiffeomorph.instGroup`: group structure under composition
    `(φ * ψ) x = φ (ψ x)`.
  * `LocallyConvex.CompactDiffeomorph.boundaryFixingSubgroup`,
    `LocallyConvex.CompactBoundaryFixingDiff`: subgroup of diffeomorphisms fixing `frontier Ω`
    pointwise.
  * `LocallyConvex.CompactContDiffMap.idMap`, `LocallyConvex.CompactDiffeomorph.kappa`:
    displacement map `κ(φ) = φ - id_Ω`, with `LocallyConvex.CompactDiffeomorph.kappa_injective`,
    `LocallyConvex.CompactDiffeomorph.kappa_one`,
    `LocallyConvex.CompactDiffeomorph.kappa_mem_boundaryVanishing_iff`, and
    `LocallyConvex.CompactDiffeomorph.kappa_mul_formula`.
* Inverse regularity bootstrap on sets with `UniqueDiffOn ℝ Ω`:
  * `LocallyConvex.CompactDiffeomorph.contDiffOn_inv_of_homeomorph_fderivWithin_isUnit`,
    `LocallyConvex.CompactDiffeomorph.ofHomeomorphFDerivWithinIsUnit`: a homeomorphism
    `e : Ω ≃ₜ Ω` whose forward canonical zero-extension is `C^m` (`1 ≤ m`) with invertible
    Fréchet derivative within `Ω` everywhere has a `C^m` inverse zero-extension.
* Induced `C^m` topology and topological group structure:
  * `LocallyConvex.CompactDiffeomorph.topology`,
    `LocallyConvex.CompactDiffeomorph.isEmbedding_toCompactContDiffMap`,
    `LocallyConvex.CompactDiffeomorph.isEmbedding_kappa`.
  * `LocallyConvex.CompactDiffeomorph.continuous_mul`,
    `LocallyConvex.CompactDiffeomorph.continuous_inv`,
    `LocallyConvex.CompactDiffeomorph.isTopologicalGroup`,
    `LocallyConvex.CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup`.

## References

* Elena Celledoni, Helge Glöckner, Jørgen Riseth, Alexander Schmeding, *Deep neural networks on
  diffeomorphism groups for optimal shape reparameterization*, arXiv:2207.11141 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Set Function Filter Topology
open scoped ContDiff NNReal

namespace LocallyConvex

/-! ### Identity map in `CompactContDiffMap` -/

namespace CompactContDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The restriction of the ambient identity map `id : E → E` to `Ω` as a `C^m` map. -/
def idMap (m : ℕ∞) (Ω : Set E) : CompactContDiffMap m Ω E :=
  ofContDiff (id : E → E) contDiff_id

@[simp, grind =]
theorem idMap_apply (m : ℕ∞) (Ω : Set E) (x : Ω) : idMap m Ω x = x.val :=
  rfl

theorem extend_idMap_eqOn (m : ℕ∞) (Ω : Set E) : EqOn (idMap m Ω).extend id Ω :=
  extend_ofContDiffOn_eqOn id contDiff_id.contDiffOn

end CompactContDiffMap

/-! ### Bundled self-diffeomorphisms on a subset `Ω ⊆ E` -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (m : ℕ∞) (Ω : Set E)

/-- A `C^m` self-diffeomorphism of a subset `Ω` of a real normed space `E`: a bijection
`Ω ≃ Ω` whose forward and inverse canonical zero-extensions to `E` are `C^m` on `Ω`. -/
structure CompactDiffeomorph extends Ω ≃ Ω where
  /-- `C^m` regularity of the canonical zero-extension of the forward map on `Ω`. -/
  protected contDiffOn_toFun' :
    ContDiffOn ℝ (m : ℕ∞ω) (Function.extend Subtype.val (fun x : Ω ↦ (toFun x : E)) 0) Ω
  /-- `C^m` regularity of the canonical zero-extension of the inverse map on `Ω`. -/
  protected contDiffOn_invFun' :
    ContDiffOn ℝ (m : ℕ∞ω) (Function.extend Subtype.val (fun x : Ω ↦ (invFun x : E)) 0) Ω

end Definition

/-- A smooth (`C^∞`) self-diffeomorphism of a subset `Ω` of a real normed space `E`. -/
abbrev CompactSmoothDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) :=
  CompactDiffeomorph (⊤ : ℕ∞) Ω

namespace CompactDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section BasicAPI

variable {m : ℕ∞} {Ω : Set E}

/-- View a `CompactDiffeomorph m Ω` as a `CompactContDiffMap m Ω E`. -/
def toCompactContDiffMap (φ : CompactDiffeomorph m Ω) : CompactContDiffMap m Ω E where
  toFun x := (φ.toFun x : E)
  contDiffOn' := φ.contDiffOn_toFun'

/-- `EquivLike` instance viewing a `CompactDiffeomorph m Ω` as a bijection `Ω ≃ Ω`. -/
instance instEquivLike : EquivLike (CompactDiffeomorph m Ω) Ω Ω where
  coe φ := φ.toFun
  inv φ := φ.invFun
  left_inv φ := φ.left_inv
  right_inv φ := φ.right_inv
  coe_injective' φ ψ h₁ _ := by
    cases φ with | mk e₁ _ _ =>
    cases ψ with | mk e₂ _ _ =>
    congr
    exact Equiv.coe_fn_injective h₁

@[ext]
theorem ext {φ ψ : CompactDiffeomorph m Ω} (h : ∀ x : Ω, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =]
theorem toCompactContDiffMap_apply (φ : CompactDiffeomorph m Ω) (x : Ω) :
    φ.toCompactContDiffMap x = (φ x : E) :=
  rfl

theorem toCompactContDiffMap_injective :
    Function.Injective (toCompactContDiffMap (m := m) (Ω := Ω)) := by
  intro φ ψ h
  ext x
  exact congrArg (fun f : CompactContDiffMap m Ω E ↦ f x) h

theorem contDiffOn_extend_toFun (φ : CompactDiffeomorph m Ω) :
    ContDiffOn ℝ (m : ℕ∞ω) φ.toCompactContDiffMap.extend Ω :=
  φ.contDiffOn_toFun'

@[continuity, fun_prop]
protected theorem continuous (φ : CompactDiffeomorph m Ω) : Continuous φ :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr φ.toCompactContDiffMap.continuous

/-- The inverse self-diffeomorphism of `φ : CompactDiffeomorph m Ω`. -/
def symm (φ : CompactDiffeomorph m Ω) : CompactDiffeomorph m Ω where
  toEquiv := φ.toEquiv.symm
  contDiffOn_toFun' := φ.contDiffOn_invFun'
  contDiffOn_invFun' := φ.contDiffOn_toFun'

@[simp, grind =]
theorem symm_symm (φ : CompactDiffeomorph m Ω) : φ.symm.symm = φ :=
  rfl

@[simp, grind =]
theorem apply_symm_apply (φ : CompactDiffeomorph m Ω) (x : Ω) : φ (φ.symm x) = x :=
  φ.right_inv x

@[simp, grind =]
theorem symm_apply_apply (φ : CompactDiffeomorph m Ω) (x : Ω) : φ.symm (φ x) = x :=
  φ.left_inv x

@[continuity, fun_prop]
protected theorem continuous_symm (φ : CompactDiffeomorph m Ω) : Continuous φ.symm :=
  φ.symm.continuous

/-- `HomeomorphClass` instance for `CompactDiffeomorph m Ω`. -/
instance instHomeomorphClass : HomeomorphClass (CompactDiffeomorph m Ω) Ω Ω where
  map_continuous φ := φ.continuous
  inv_continuous φ := φ.continuous_symm

/-- The underlying homeomorphism `Ω ≃ₜ Ω` of a `CompactDiffeomorph m Ω`. -/
def toHomeomorph (φ : CompactDiffeomorph m Ω) : Ω ≃ₜ Ω where
  toEquiv := φ.toEquiv
  continuous_toFun := φ.continuous
  continuous_invFun := φ.continuous_symm

@[simp, grind =]
theorem toHomeomorph_apply (φ : CompactDiffeomorph m Ω) (x : Ω) : φ.toHomeomorph x = φ x :=
  rfl

@[simp, grind =]
theorem toHomeomorph_symm (φ : CompactDiffeomorph m Ω) :
    φ.toHomeomorph.symm = φ.symm.toHomeomorph :=
  rfl

/-- The identity `C^m` self-diffeomorphism of `Ω`. -/
def refl (m : ℕ∞) (Ω : Set E) : CompactDiffeomorph m Ω where
  toEquiv := Equiv.refl Ω
  contDiffOn_toFun' := (CompactContDiffMap.idMap m Ω).contDiffOn_extend
  contDiffOn_invFun' := (CompactContDiffMap.idMap m Ω).contDiffOn_extend

@[simp, grind =]
theorem refl_apply (x : Ω) : refl m Ω x = x :=
  rfl

@[simp, grind =]
theorem refl_symm : (refl m Ω).symm = refl m Ω :=
  rfl

/-- Composition of zero-extensions of two `C^m` self-diffeomorphisms is `C^m` on `Ω`. -/
theorem contDiffOn_comp_extend (φ ψ : CompactDiffeomorph m Ω) :
    ContDiffOn ℝ (m : ℕ∞ω)
      (Function.extend Subtype.val (fun x : Ω ↦ (ψ (φ x) : E)) 0) Ω := by
  have hmaps : MapsTo φ.toCompactContDiffMap.extend Ω Ω := fun x hx ↦ by
    rw [φ.toCompactContDiffMap.extend_apply_of_mem hx]
    exact (φ ⟨x, hx⟩).property
  have hcomp : ContDiffOn ℝ (m : ℕ∞ω)
      (ψ.toCompactContDiffMap.extend ∘ φ.toCompactContDiffMap.extend) Ω :=
    ψ.contDiffOn_extend_toFun.comp φ.contDiffOn_extend_toFun hmaps
  exact CompactContDiffMap.contDiffOn_extend_of_eqOn hcomp fun x ↦ by
    simp only [Function.comp_apply, φ.toCompactContDiffMap.extend_coe,
      toCompactContDiffMap_apply, ψ.toCompactContDiffMap.extend_apply_of_mem (φ x).property,
      Subtype.coe_eta]

/-- Composition `φ.trans ψ` of two `C^m` self-diffeomorphisms, acting as `x ↦ ψ (φ x)`. -/
def trans (φ ψ : CompactDiffeomorph m Ω) : CompactDiffeomorph m Ω where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  contDiffOn_toFun' := contDiffOn_comp_extend φ ψ
  contDiffOn_invFun' := contDiffOn_comp_extend ψ.symm φ.symm

@[simp, grind =]
theorem trans_apply (φ ψ : CompactDiffeomorph m Ω) (x : Ω) : φ.trans ψ x = ψ (φ x) :=
  rfl

@[simp, grind =]
theorem trans_symm (φ ψ : CompactDiffeomorph m Ω) :
    (φ.trans ψ).symm = ψ.symm.trans φ.symm :=
  rfl

/-- Forget regularity along `n ≤ m`, viewing a `C^m` self-diffeomorphism as a `C^n` one. -/
def ofLe {n : ℕ∞} (hnm : n ≤ m) (φ : CompactDiffeomorph m Ω) : CompactDiffeomorph n Ω where
  toEquiv := φ.toEquiv
  contDiffOn_toFun' := φ.contDiffOn_toFun'.of_le (mod_cast hnm)
  contDiffOn_invFun' := φ.contDiffOn_invFun'.of_le (mod_cast hnm)

@[simp, grind =]
theorem ofLe_apply {n : ℕ∞} (hnm : n ≤ m) (φ : CompactDiffeomorph m Ω) (x : Ω) :
    φ.ofLe hnm x = φ x :=
  rfl

/-! ### Group structure -/

/-- The identity self-diffeomorphism is the multiplicative identity `1`. -/
instance instOne : One (CompactDiffeomorph m Ω) where
  one := refl m Ω

/-- Multiplication of self-diffeomorphisms is composition: `(φ * ψ) x = φ (ψ x)`. -/
instance instMul : Mul (CompactDiffeomorph m Ω) where
  mul φ ψ := ψ.trans φ

/-- Inversion in the self-diffeomorphism group is `CompactDiffeomorph.symm`. -/
instance instInv : Inv (CompactDiffeomorph m Ω) where
  inv φ := φ.symm

/-- `CompactDiffeomorph m Ω` is inhabited by `1`. -/
instance instInhabited : Inhabited (CompactDiffeomorph m Ω) :=
  ⟨1⟩

/-- Group structure on `CompactDiffeomorph m Ω` under composition `(φ * ψ) x = φ (ψ x)`. -/
instance instGroup : Group (CompactDiffeomorph m Ω) where
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel φ := ext fun x ↦ φ.symm_apply_apply x

@[simp, grind =]
theorem one_apply (x : Ω) : (1 : CompactDiffeomorph m Ω) x = x :=
  rfl

@[simp, grind =]
theorem mul_apply (φ ψ : CompactDiffeomorph m Ω) (x : Ω) : (φ * ψ) x = φ (ψ x) :=
  rfl

@[simp, grind =]
theorem inv_apply (φ : CompactDiffeomorph m Ω) (x : Ω) : φ⁻¹ x = φ.symm x :=
  rfl

theorem inv_def (φ : CompactDiffeomorph m Ω) : φ⁻¹ = φ.symm :=
  rfl

@[simp, grind =]
theorem toCompactContDiffMap_one :
    (1 : CompactDiffeomorph m Ω).toCompactContDiffMap = CompactContDiffMap.idMap m Ω :=
  rfl

/-! ### Boundary-fixing subgroup and global chart `κ` -/

/-- The subgroup of `C^m` self-diffeomorphisms of `Ω` fixing the topological frontier
`frontier Ω` pointwise. -/
def boundaryFixingSubgroup (m : ℕ∞) (Ω : Set E) : Subgroup (CompactDiffeomorph m Ω) where
  carrier := {φ | ∀ x : Ω, x.val ∈ frontier Ω → φ x = x}
  mul_mem' {φ ψ} hφ hψ x hx := by
    rw [mul_apply, hψ x hx, hφ x hx]
  one_mem' _ _ := rfl
  inv_mem' {φ} hφ x hx := by
    have h := congrArg (fun y : Ω ↦ φ.symm y) (hφ x hx)
    simpa only [inv_apply, symm_apply_apply] using h.symm

@[simp, grind =]
theorem mem_boundaryFixingSubgroup_iff {φ : CompactDiffeomorph m Ω} :
    φ ∈ boundaryFixingSubgroup m Ω ↔ ∀ x : Ω, x.val ∈ frontier Ω → φ x = x :=
  Iff.rfl

/-- The global displacement chart `κ(φ) = φ - id_Ω` from `CompactDiffeomorph m Ω` into
`CompactContDiffMap m Ω E`. -/
def kappa (φ : CompactDiffeomorph m Ω) : CompactContDiffMap m Ω E :=
  φ.toCompactContDiffMap - CompactContDiffMap.idMap m Ω

@[simp, grind =]
theorem kappa_apply (φ : CompactDiffeomorph m Ω) (x : Ω) : kappa φ x = (φ x : E) - x.val :=
  rfl

theorem kappa_injective : Function.Injective (kappa (m := m) (Ω := Ω)) := by
  intro φ ψ h
  apply toCompactContDiffMap_injective
  exact sub_left_injective h

@[simp, grind =]
theorem kappa_one : kappa (1 : CompactDiffeomorph m Ω) = 0 := by
  ext x
  simp [kappa]

theorem kappa_mem_boundaryVanishing_iff {φ : CompactDiffeomorph m Ω} :
    kappa φ ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E ↔
      φ ∈ boundaryFixingSubgroup m Ω := by
  simp only [CompactContDiffMap.mem_boundaryVanishingSubmodule_iff, mem_boundaryFixingSubgroup_iff,
    kappa_apply, sub_eq_zero, Subtype.ext_iff]

theorem kappa_mul_formula (φ ψ : CompactDiffeomorph m Ω) (x : Ω) :
    kappa (φ * ψ) x = kappa ψ x + kappa φ (ψ x) := by
  simp only [kappa_apply, mul_apply]
  abel

end BasicAPI

end CompactDiffeomorph

/-- The subgroup of boundary-fixing `C^m` self-diffeomorphisms of `Ω`. -/
abbrev CompactBoundaryFixingDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ∞) (Ω : Set E) :=
  CompactDiffeomorph.boundaryFixingSubgroup m Ω

/-! ### Inverse regularity bootstrap on compact sets with `UniqueDiffOn ℝ Ω` -/

namespace CompactDiffeomorph

section InverseBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Inverse regularity bootstrap: on a set `Ω` with `UniqueDiffOn ℝ Ω`, if `e : Ω ≃ₜ Ω` is a
homeomorphism whose forward zero-extension is `C^m` (`1 ≤ m`) with invertible Fréchet derivative
within `Ω` at every point of `Ω`, then the inverse zero-extension is also `C^m` on `Ω`. -/
theorem contDiffOn_inv_of_homeomorph_fderivWithin_isUnit {m : ℕ∞} {Ω : Set E}
    (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m) (e : Ω ≃ₜ Ω)
    (hF : ContDiffOn ℝ (m : ℕ∞ω)
      (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) Ω)
    (hunit : ∀ x ∈ Ω, IsUnit (fderivWithin ℝ
      (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) Ω x)) :
    ContDiffOn ℝ (m : ℕ∞ω)
      (Function.extend Subtype.val (fun x : Ω ↦ (e.symm x : E)) 0) Ω := by
  set F : E → E := Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0
  set G : E → E := Function.extend Subtype.val (fun x : Ω ↦ (e.symm x : E)) 0
  have hF_mem : ∀ x : Ω, F x.val = (e x : E) := fun x ↦
    Subtype.val_injective.extend_apply (fun x : Ω ↦ (e x : E)) 0 x
  have hG_mem : ∀ x : Ω, G x.val = (e.symm x : E) := fun x ↦
    Subtype.val_injective.extend_apply (fun x : Ω ↦ (e.symm x : E)) 0 x
  have hG_maps : MapsTo G Ω Ω := fun y hy ↦ by
    rw [hG_mem ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have hFG : ∀ y ∈ Ω, F (G y) = y := fun y hy ↦ by
    rw [hG_mem ⟨y, hy⟩, hF_mem (e.symm ⟨y, hy⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  have hG_cont : ContinuousOn G Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun y : Ω ↦ (e.symm y : E)) :=
      continuous_subtypeVal.comp e.symm.continuous
    exact hcont.congr fun y ↦ (hG_mem y).symm
  have hG_tendsto : ∀ y ∈ Ω, Tendsto G (𝓝[Ω] y) (𝓝[Ω] (G y)) := fun y hy ↦
    tendsto_nhdsWithin_iff.mpr ⟨hG_cont y hy, eventually_nhdsWithin_of_forall hG_maps⟩
  have hF_diff : DifferentiableOn ℝ F Ω :=
    hF.differentiableOn (by
      have h1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast h1m
      exact ne_of_gt (lt_of_lt_of_le (by simp) h1))
  have hG_hasFDeriv : ∀ y ∈ Ω,
      HasFDerivWithinAt G (Ring.inverse (fderivWithin ℝ F Ω (G y))) Ω y := by
    intro y hy
    obtain ⟨u, hu⟩ := hunit (G y) (hG_maps hy)
    let L : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
    have hL_val : (L : E →L[ℝ] E) = fderivWithin ℝ F Ω (G y) := hu
    have hF_at : HasFDerivWithinAt F (L : E →L[ℝ] E) Ω (G y) := by
      rw [hL_val]
      exact (hF_diff (G y) (hG_maps hy)).hasFDerivWithinAt
    have hG_at : HasFDerivWithinAt G (L.symm : E →L[ℝ] E) Ω y :=
      HasFDerivWithinAt.of_local_left_inverse (hG_tendsto y hy) hF_at hy
        (eventually_nhdsWithin_of_forall hFG)
    have hL_inv : (L.symm : E →L[ℝ] E) = Ring.inverse (fderivWithin ℝ F Ω (G y)) := by
      rw [← hu, Ring.inverse_unit]
      rfl
    rwa [hL_inv] at hG_at
  have hG_diff : DifferentiableOn ℝ G Ω :=
    fun y hy ↦ (hG_hasFDeriv y hy).differentiableWithinAt
  have hG_fderiv : EqOn (fderivWithin ℝ G Ω)
      (fun y ↦ Ring.inverse (fderivWithin ℝ F Ω (G y))) Ω :=
    fun y hy ↦ (hG_hasFDeriv y hy).fderivWithin (hΩu y hy)
  have hstep : ∀ k : ℕ, (k : ℕ∞) ≤ m → ContDiffOn ℝ (k : ℕ∞ω) G Ω := by
    intro k
    induction k with
    | zero =>
      intro _
      exact contDiffOn_zero.mpr hG_cont
    | succ k ih =>
      intro hkm
      have hk_le : (k : ℕ∞) ≤ m := le_trans (by exact_mod_cast Nat.le_succ k) hkm
      have hGk : ContDiffOn ℝ (k : ℕ∞ω) G Ω := ih hk_le
      have hFk1 : ContDiffOn ℝ ((k : ℕ∞ω) + 1) F Ω :=
        hF.of_le (by exact_mod_cast hkm)
      have hF'k : ContDiffOn ℝ (k : ℕ∞ω) (fderivWithin ℝ F Ω) Ω :=
        ((contDiffOn_succ_iff_fderivWithin hΩu).mp hFk1).2.2
      have hcomp_deriv : ContDiffOn ℝ (k : ℕ∞ω) (fun y ↦ fderivWithin ℝ F Ω (G y)) Ω :=
        hF'k.comp hGk hG_maps
      have hinv_comp : ContDiffOn ℝ (k : ℕ∞ω)
          (fun y ↦ Ring.inverse (fderivWithin ℝ F Ω (G y))) Ω := by
        intro y hy
        obtain ⟨u, hu⟩ := hunit (G y) (hG_maps hy)
        have hring : ContDiffAt ℝ (k : ℕ∞ω) Ring.inverse (fderivWithin ℝ F Ω (G y)) := by
          rw [← hu]
          exact contDiffAt_ringInverse ℝ u
        exact hring.comp_contDiffWithinAt y (hcomp_deriv y hy)
      have hG'_cd : ContDiffOn ℝ (k : ℕ∞ω) (fderivWithin ℝ G Ω) Ω :=
        hinv_comp.congr hG_fderiv
      have hsucc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) G Ω :=
        (contDiffOn_succ_iff_fderivWithin hΩu).mpr ⟨hG_diff, fun h ↦ by simp at h, hG'_cd⟩
      simpa [Nat.cast_add, Nat.cast_one] using hsucc
  cases m with
  | top =>
    exact contDiffOn_infty.mpr fun k ↦ hstep k le_top
  | coe n =>
    exact hstep n le_rfl

/-- Construct a `CompactDiffeomorph m Ω` from a homeomorphism `e : Ω ≃ₜ Ω` whose forward
zero-extension is `C^m` (`1 ≤ m`) with invertible Fréchet derivative within `Ω` everywhere. -/
def ofHomeomorphFDerivWithinIsUnit {m : ℕ∞} {Ω : Set E}
    (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m) (e : Ω ≃ₜ Ω)
    (hF : ContDiffOn ℝ (m : ℕ∞ω)
      (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) Ω)
    (hunit : ∀ x ∈ Ω, IsUnit (fderivWithin ℝ
      (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) Ω x)) :
    CompactDiffeomorph m Ω where
  toEquiv := e.toEquiv
  contDiffOn_toFun' := hF
  contDiffOn_invFun' := contDiffOn_inv_of_homeomorph_fderivWithin_isUnit hΩu h1m e hF hunit

@[simp, grind =]
theorem ofHomeomorphFDerivWithinIsUnit_apply {m : ℕ∞} {Ω : Set E}
    (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m) (e : Ω ≃ₜ Ω)
    (hF : ContDiffOn ℝ (m : ℕ∞ω)
      (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) Ω)
    (hunit : ∀ x ∈ Ω, IsUnit (fderivWithin ℝ
      (Function.extend Subtype.val (fun x : Ω ↦ (e x : E)) 0) Ω x)) (x : Ω) :
    ofHomeomorphFDerivWithinIsUnit hΩu h1m e hF hunit x = e x :=
  rfl

end InverseBootstrap

/-! ### Induced `C^m` topology and topological group structure -/

section TopologicalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `C^m` topology on `CompactDiffeomorph m Ω`, induced by the inclusion
`toCompactContDiffMap` into `(CompactContDiffMap m Ω E, CompactContDiffMap.topology hΩ hΩu)`. -/
@[instance_reducible]
def topology {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    TopologicalSpace (CompactDiffeomorph m Ω) :=
  TopologicalSpace.induced toCompactContDiffMap (CompactContDiffMap.topology hΩ hΩu)

theorem isEmbedding_toCompactContDiffMap {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Topology.IsEmbedding (CompactDiffeomorph m Ω) (CompactContDiffMap m Ω E)
      (topology hΩ hΩu) (CompactContDiffMap.topology hΩ hΩu) toCompactContDiffMap :=
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  ⟨⟨rfl⟩, toCompactContDiffMap_injective⟩

theorem isEmbedding_kappa {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Topology.IsEmbedding (CompactDiffeomorph m Ω) (CompactContDiffMap m Ω E)
      (topology hΩ hΩu) (CompactContDiffMap.topology hΩ hΩu) kappa := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  have _ : IsTopologicalAddGroup (CompactContDiffMap m Ω E) :=
    CompactContDiffMap.isTopologicalAddGroup hΩ hΩu
  have htr : Topology.IsEmbedding
      (fun f : CompactContDiffMap m Ω E ↦ f - CompactContDiffMap.idMap m Ω) :=
    (Homeomorph.subRight (CompactContDiffMap.idMap m Ω)).isEmbedding
  exact htr.comp (isEmbedding_toCompactContDiffMap hΩ hΩu)

theorem continuous_toCompactContDiffMap {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactDiffeomorph m Ω) (CompactContDiffMap m Ω E)
      (topology hΩ hΩu) (CompactContDiffMap.topology hΩ hΩu) toCompactContDiffMap :=
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  (isEmbedding_toCompactContDiffMap hΩ hΩu).continuous

theorem continuous_kappa {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactDiffeomorph m Ω) (CompactContDiffMap m Ω E)
      (topology hΩ hΩu) (CompactContDiffMap.topology hΩ hΩu) kappa :=
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  (isEmbedding_kappa hΩ hΩu).continuous

/-- Characterization of convergence in `CompactContDiffMap.topology hΩ hΩu`: a filter `l` tends
to `u₀` iff for every `k ≤ m` and `ε > 0`, eventually `derivNorm k (u a - u₀) < ε`. -/
private theorem tendsto_compactContDiffMap_iff {α : Type*} {l : Filter α}
    {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {u : α → CompactContDiffMap m Ω E} {u₀ : CompactContDiffMap m Ω E} :
    Tendsto u l (@nhds _ (CompactContDiffMap.topology hΩ hΩu) u₀) ↔
      ∀ (k : ℕ) (_ : (k : ℕ∞) ≤ m) (ε : ℝ), 0 < ε →
        ∀ᶠ a in l, CompactContDiffMap.derivNorm k (u a - u₀) < ε := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  have hws := CompactContDiffMap.withSeminorms_derivSeminormFamily (m := m) (F := E) hΩ hΩu
  rw [hws.tendsto_nhds u u₀]
  constructor
  · intro h k hkm ε hε
    simpa [CompactContDiffMap.derivSeminormFamily_apply, CompactContDiffMap.derivSeminorm_apply]
      using h ⟨k, hkm⟩ ε hε
  · intro h ⟨k, hkm⟩ ε hε
    simpa [CompactContDiffMap.derivSeminormFamily_apply, CompactContDiffMap.derivSeminorm_apply]
      using h k hkm ε hε

/-- Joint continuity of evaluation `(f, x) ↦ iteratedFDerivWithin ℝ k f.extend Ω x` on
`CompactContDiffMap m Ω E × Ω` for every `k ≤ m`. -/
private theorem tendsto_iteratedFDerivWithin_eval {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f₀ : CompactContDiffMap m Ω E) (x₀ : Ω) :
    Tendsto (fun p : CompactContDiffMap m Ω E × Ω ↦
        iteratedFDerivWithin ℝ k p.1.extend Ω p.2.val)
      (@nhds _ (@instTopologicalSpaceProd _ _ (CompactContDiffMap.topology hΩ hΩu) _) (f₀, x₀))
      (𝓝 (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.val)) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont₀ : Continuous (fun x : Ω ↦ iteratedFDerivWithin ℝ k f₀.extend Ω x.val) :=
    (f₀.contDiffOn_extend.continuousOn_iteratedFDerivWithin (mod_cast hkm) hΩu).comp_continuous
      continuous_subtypeVal (fun x ↦ x.property)
  have hx_ev : ∀ᶠ x in 𝓝 x₀,
      dist (iteratedFDerivWithin ℝ k f₀.extend Ω x.val)
        (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.val) < ε / 2 :=
    (Metric.tendsto_nhds.mp (hcont₀.tendsto x₀)) (ε / 2) (half_pos hε)
  have hf_ev : ∀ᶠ f in 𝓝 f₀, CompactContDiffMap.derivNorm k (f - f₀) < ε / 2 :=
    (tendsto_compactContDiffMap_iff hΩ hΩu).mp tendsto_id k hkm (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [hf_ev.prod_mk hx_ev] with ⟨f, x⟩ ⟨hf, hx⟩
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hdiff : iteratedFDerivWithin ℝ k f.extend Ω x.val -
      iteratedFDerivWithin ℝ k f₀.extend Ω x.val =
      iteratedFDerivWithin ℝ k (f - f₀).extend Ω x.val := by
    rw [CompactContDiffMap.extend_sub,
      iteratedFDerivWithin_sub_apply
        ((f.contDiffOn_extend.of_le hkm').contDiffWithinAt x.property)
        ((f₀.contDiffOn_extend.of_le hkm').contDiffWithinAt x.property) hΩu x.property]
  have h1 : dist (iteratedFDerivWithin ℝ k f.extend Ω x.val)
      (iteratedFDerivWithin ℝ k f₀.extend Ω x.val) < ε / 2 := by
    rw [dist_eq_norm, hdiff]
    exact (CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm
      (f - f₀) x.property).trans_lt hf
  calc
    dist (iteratedFDerivWithin ℝ k f.extend Ω x.val)
        (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.val)
        ≤ dist (iteratedFDerivWithin ℝ k f.extend Ω x.val)
            (iteratedFDerivWithin ℝ k f₀.extend Ω x.val) +
          dist (iteratedFDerivWithin ℝ k f₀.extend Ω x.val)
            (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.val) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hx
    _ = ε := add_halves ε

/-- Joint continuity of evaluation `(φ, x) ↦ φ x` on `CompactDiffeomorph m Ω × Ω`. -/
private theorem continuous_eval_diffeo {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactDiffeomorph m Ω × Ω) Ω
      (@instTopologicalSpaceProd _ _ (topology hΩ hΩu) _) _ (fun p ↦ p.1 p.2) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  rw [continuous_iff_continuousAt]
  intro ⟨φ₀, x₀⟩
  have h0 := tendsto_iteratedFDerivWithin_eval hΩ hΩu (by simp : ((0 : ℕ) : ℕ∞) ≤ m)
    φ₀.toCompactContDiffMap x₀
  have hcurry := ((continuousMultilinearCurryFin0 ℝ E E).continuous.tendsto _).comp h0
  have hto : Tendsto (fun p : CompactDiffeomorph m Ω × Ω ↦ (p.1.toCompactContDiffMap, p.2))
      (𝓝 (φ₀, x₀)) (𝓝 (φ₀.toCompactContDiffMap, x₀)) :=
    ((continuous_toCompactContDiffMap hΩ hΩu).prodMap continuous_id).tendsto (φ₀, x₀)
  have hcomp := hcurry.comp hto
  have htarget : continuousMultilinearCurryFin0 ℝ E E
      (iteratedFDerivWithin ℝ 0 φ₀.toCompactContDiffMap.extend Ω x₀.val) = (φ₀ x₀ : E) := by
    simp [iteratedFDerivWithin_zero_apply]
  rw [htarget] at hcomp
  exact hcomp.congr fun ⟨φ, x⟩ ↦ by simp [iteratedFDerivWithin_zero_apply]

/-- Joint continuity of inverse evaluation `(φ, x) ↦ φ⁻¹ x` on `CompactDiffeomorph m Ω × Ω`. -/
private theorem continuous_inv_eval_diffeo {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactDiffeomorph m Ω × Ω) Ω
      (@instTopologicalSpaceProd _ _ (topology hΩ hΩu) _) _ (fun p ↦ p.1⁻¹ p.2) := by
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  exact TauCeti.continuous_equiv_symm_eval (fun φ : CompactDiffeomorph m Ω ↦ φ.toEquiv)
    (continuous_eval_diffeo hΩ hΩu)

/-- Utility: turning pointwise joint convergence of `k`-th derivatives over compact `Ω` into
uniform convergence of `derivNorm k` for `C^m` maps. -/
private theorem tendsto_derivNorm_of_joint_tendsto {α : Type*} {l : Filter α}
    {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m)
    {u : α → CompactContDiffMap m Ω E} {u₀ : CompactContDiffMap m Ω E}
    (hjoint : ∀ x₀ : Ω,
      Tendsto (fun p : α × Ω ↦ iteratedFDerivWithin ℝ k (u p.1).extend Ω p.2.val)
        (l ×ˢ 𝓝 x₀) (𝓝 (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.val))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, CompactContDiffMap.derivNorm k (u a - u₀) < ε := by
  intro ε hε
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hcont₀ : Continuous (fun x : Ω ↦ iteratedFDerivWithin ℝ k u₀.extend Ω x.val) :=
    (u₀.contDiffOn_extend.continuousOn_iteratedFDerivWithin hkm' hΩu).comp_continuous
      continuous_subtypeVal (fun x ↦ x.property)
  have hball_pt : ∀ x₀ : Ω, ∀ᶠ p : α × Ω in l ×ˢ 𝓝 x₀,
      ‖iteratedFDerivWithin ℝ k (u p.1 - u₀).extend Ω p.2.val‖ < ε / 2 := by
    intro x₀
    have h1 : ∀ᶠ p : α × Ω in l ×ˢ 𝓝 x₀,
        dist (iteratedFDerivWithin ℝ k (u p.1).extend Ω p.2.val)
          (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.val) < ε / 4 :=
      (Metric.tendsto_nhds.mp (hjoint x₀)) (ε / 4) (by linarith)
    have h2 : ∀ᶠ x : Ω in 𝓝 x₀,
        dist (iteratedFDerivWithin ℝ k u₀.extend Ω x.val)
          (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.val) < ε / 4 :=
      (Metric.tendsto_nhds.mp (hcont₀.tendsto x₀)) (ε / 4) (by linarith)
    have h2' : ∀ᶠ p : α × Ω in l ×ˢ 𝓝 x₀,
        dist (iteratedFDerivWithin ℝ k u₀.extend Ω p.2.val)
          (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.val) < ε / 4 :=
      Filter.tendsto_snd.eventually h2
    filter_upwards [h1, h2'] with ⟨a, x⟩ ha hx
    rw [CompactContDiffMap.extend_sub,
      iteratedFDerivWithin_sub_apply
        (((u a).contDiffOn_extend.of_le hkm').contDiffWithinAt x.property)
        ((u₀.contDiffOn_extend.of_le hkm').contDiffWithinAt x.property) hΩu x.property,
      ← dist_eq_norm]
    calc
      dist (iteratedFDerivWithin ℝ k (u a).extend Ω x.val)
          (iteratedFDerivWithin ℝ k u₀.extend Ω x.val)
          ≤ dist (iteratedFDerivWithin ℝ k (u a).extend Ω x.val)
              (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.val) +
            dist (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.val)
              (iteratedFDerivWithin ℝ k u₀.extend Ω x.val) := dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := by rw [dist_comm (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.val)]; linarith
      _ = ε / 2 := by ring
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  have huniv : ∀ᶠ a in l, ∀ x ∈ (Set.univ : Set Ω),
      ‖iteratedFDerivWithin ℝ k (u a - u₀).extend Ω x.val‖ < ε / 2 := by
    have hex : ∀ x₀ : Ω, ∃ U ∈ l, ∃ V ∈ 𝓝 x₀, ∀ a ∈ U, ∀ x ∈ V,
        ‖iteratedFDerivWithin ℝ k (u a - u₀).extend Ω x.val‖ < ε / 2 :=
      fun x₀ ↦ Filter.eventually_prod_iff.mp (hball_pt x₀) |> fun ⟨p, hp, q, hq, hpq⟩ ↦
        ⟨{a | p a}, hp, {x | q x}, hq, fun a ha x hx ↦ hpq ha hx⟩
    choose U hU V hV hUV using hex
    have hcov : (Set.univ : Set Ω) ⊆ ⋃ x₀ : Ω, interior (V x₀) := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hV x)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x₀ ↦ interior (V x₀))
      (fun _ ↦ isOpen_interior) hcov
    have hUt : (⋂ x₀ ∈ t, U x₀) ∈ l := (Filter.biInter_finset_mem t).mpr fun x₀ _ ↦ hU x₀
    filter_upwards [hUt] with a ha x hx
    obtain ⟨x₀, hx₀t, hxV⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact hUV x₀ a (Set.mem_iInter₂.mp ha x₀ hx₀t) x (interior_subset hxV)
  filter_upwards [huniv] with a ha
  have hle : CompactContDiffMap.derivNorm k (u a - u₀) ≤ ε / 2 :=
    CompactContDiffMap.derivNorm_le_of_forall_le (u a - u₀) (by linarith) fun x hx ↦
      le_of_lt (ha ⟨x, hx⟩ (Set.mem_univ _))
  linarith

/-- Multiplication (composition) in `CompactDiffeomorph m Ω` is jointly continuous in the `C^m`
topology for any compact `Ω` with `UniqueDiffOn ℝ Ω`. -/
theorem continuous_mul {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) (CompactDiffeomorph m Ω)
      (@instTopologicalSpaceProd _ _ (topology hΩ hΩu) (topology hΩ hΩu)) (topology hΩ hΩu)
      (fun p ↦ p.1 * p.2) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  rw [(isEmbedding_toCompactContDiffMap hΩ hΩu).continuous_iff, continuous_iff_continuousAt]
  intro ⟨φ₀, ψ₀⟩
  rw [ContinuousAt, tendsto_compactContDiffMap_iff hΩ hΩu]
  intro k hkm ε hε
  refine tendsto_derivNorm_of_joint_tendsto hΩ hΩu hkm (fun x₀ ↦ ?_) ε hε
  have hmaps : ∀ ψ : CompactDiffeomorph m Ω, MapsTo ψ.toCompactContDiffMap.extend Ω Ω :=
    fun ψ x hx ↦ by
      rw [ψ.toCompactContDiffMap.extend_apply_of_mem hx]
      exact (ψ ⟨x, hx⟩).property
  have hcomp_eq : ∀ (φ ψ : CompactDiffeomorph m Ω) (x : Ω),
      iteratedFDerivWithin ℝ k (φ * ψ).toCompactContDiffMap.extend Ω x.val =
        (ftaylorSeriesWithin ℝ φ.toCompactContDiffMap.extend Ω (ψ x).val).taylorComp
          (ftaylorSeriesWithin ℝ ψ.toCompactContDiffMap.extend Ω x.val) k := by
    intro φ ψ x
    have hcongr : iteratedFDerivWithin ℝ k (φ * ψ).toCompactContDiffMap.extend Ω x.val =
        iteratedFDerivWithin ℝ k
          (φ.toCompactContDiffMap.extend ∘ ψ.toCompactContDiffMap.extend) Ω x.val :=
      CompactContDiffMap.iteratedFDerivWithin_extend_eq_of_eqOn (φ * ψ).toCompactContDiffMap
        (fun y ↦ by
          simp only [Function.comp_apply, ψ.toCompactContDiffMap.extend_coe,
            toCompactContDiffMap_apply, φ.toCompactContDiffMap.extend_apply_of_mem (ψ y).property,
            Subtype.coe_eta, mul_apply]) k x.property
    rw [hcongr]
    have h := iteratedFDerivWithin_comp (𝕜 := ℝ) (n := (m : ℕ∞ω))
      (φ.contDiffOn_extend_toFun.contDiffWithinAt (hmaps ψ x.property))
      (ψ.contDiffOn_extend_toFun.contDiffWithinAt x.property)
      hΩu hΩu x.property (hmaps ψ) (mod_cast hkm)
    simpa only [ψ.toCompactContDiffMap.extend_coe, toCompactContDiffMap_apply] using h
  have hq : ∀ j ≤ k, Tendsto
      (fun a : (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) × Ω ↦
        ftaylorSeriesWithin ℝ a.1.1.toCompactContDiffMap.extend Ω (a.1.2 a.2).val j)
      (𝓝 (φ₀, ψ₀) ×ˢ 𝓝 x₀)
      (𝓝 (ftaylorSeriesWithin ℝ φ₀.toCompactContDiffMap.extend Ω (ψ₀ x₀).val j)) := by
    intro j hjk
    have hjm : (j : ℕ∞) ≤ m := le_trans (by exact_mod_cast hjk) hkm
    have hev := tendsto_iteratedFDerivWithin_eval hΩ hΩu hjm φ₀.toCompactContDiffMap (ψ₀ x₀)
    have harg : Tendsto
        (fun a : (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) × Ω ↦
          (a.1.1.toCompactContDiffMap, a.1.2 a.2))
        (𝓝 (φ₀, ψ₀) ×ˢ 𝓝 x₀) (𝓝 (φ₀.toCompactContDiffMap, ψ₀ x₀)) := by
      rw [← nhds_prod_eq]
      have h1 : Continuous
          (fun a : (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) × Ω ↦
            a.1.1.toCompactContDiffMap) :=
        (continuous_toCompactContDiffMap hΩ hΩu).comp (continuous_fst.comp continuous_fst)
      have h2 : Continuous
          (fun a : (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) × Ω ↦ a.1.2 a.2) :=
        (continuous_eval_diffeo hΩ hΩu).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      exact (h1.prodMk h2).tendsto ((φ₀, ψ₀), x₀)
    exact hev.comp harg
  have hp : ∀ j, 1 ≤ j → j ≤ k → Tendsto
      (fun a : (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) × Ω ↦
        ftaylorSeriesWithin ℝ a.1.2.toCompactContDiffMap.extend Ω a.2.val j)
      (𝓝 (φ₀, ψ₀) ×ˢ 𝓝 x₀)
      (𝓝 (ftaylorSeriesWithin ℝ ψ₀.toCompactContDiffMap.extend Ω x₀.val j)) := by
    intro j _ hjk
    have hjm : (j : ℕ∞) ≤ m := le_trans (by exact_mod_cast hjk) hkm
    have hev := tendsto_iteratedFDerivWithin_eval hΩ hΩu hjm ψ₀.toCompactContDiffMap x₀
    have harg : Tendsto
        (fun a : (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) × Ω ↦
          (a.1.2.toCompactContDiffMap, a.2))
        (𝓝 (φ₀, ψ₀) ×ˢ 𝓝 x₀) (𝓝 (ψ₀.toCompactContDiffMap, x₀)) := by
      rw [← nhds_prod_eq]
      have h1 : Continuous
          (fun a : (CompactDiffeomorph m Ω × CompactDiffeomorph m Ω) × Ω ↦
            a.1.2.toCompactContDiffMap) :=
        (continuous_toCompactContDiffMap hΩ hΩu).comp (continuous_snd.comp continuous_fst)
      exact (h1.prodMk continuous_snd).tendsto ((φ₀, ψ₀), x₀)
    exact hev.comp harg
  have ht := Filter.Tendsto.taylorComp hq hp
  rw [← hcomp_eq φ₀ ψ₀ x₀] at ht
  exact ht.congr fun a ↦ (hcomp_eq a.1.1 a.1.2 a.2).symm

/-- Inversion in `CompactDiffeomorph m Ω` is continuous in the `C^m` topology for any compact `Ω`
with `UniqueDiffOn ℝ Ω` in a Banach space `E`. -/
theorem continuous_inv [CompleteSpace E] {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactDiffeomorph m Ω) (CompactDiffeomorph m Ω)
      (topology hΩ hΩu) (topology hΩ hΩu) Inv.inv := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  rw [(isEmbedding_toCompactContDiffMap hΩ hΩu).continuous_iff, continuous_iff_continuousAt]
  intro φ₀
  rw [ContinuousAt, tendsto_compactContDiffMap_iff hΩ hΩu]
  intro k hkm ε hε
  refine tendsto_derivNorm_of_joint_tendsto hΩ hΩu hkm (fun x₀ ↦ ?_) ε hε
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · have hev : Tendsto (fun p : CompactDiffeomorph m Ω × Ω ↦ (p.1⁻¹ p.2 : E))
          (𝓝 φ₀ ×ˢ 𝓝 x₀) (𝓝 (φ₀⁻¹ x₀ : E)) := by
        rw [← nhds_prod_eq]
        exact (continuous_subtypeVal.comp (continuous_inv_eval_diffeo hΩ hΩu)).tendsto (φ₀, x₀)
      have h0 := ((continuousMultilinearCurryFin0 ℝ E E).symm.continuous.tendsto _).comp hev
      have htarget : (continuousMultilinearCurryFin0 ℝ E E).symm (φ₀⁻¹ x₀ : E) =
          iteratedFDerivWithin ℝ 0 φ₀⁻¹.toCompactContDiffMap.extend Ω x₀.val := by
        simp [iteratedFDerivWithin_zero_eq_comp]
      rw [htarget] at h0
      exact h0.congr fun ⟨φ, x⟩ ↦ by
        simp [iteratedFDerivWithin_zero_eq_comp]
    · have h1m : (1 : ℕ∞) ≤ m := le_trans (by exact_mod_cast Nat.succ_pos k) hkm
      have h1m_nat : ((1 : ℕ) : ℕ∞) ≤ m := by simpa using h1m
      have hm_ne : ((m : ℕ∞ω)) ≠ 0 := by
        have h1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast h1m
        exact ne_of_gt (lt_of_lt_of_le (by simp) h1)
      have hmaps_fwd : ∀ φ : CompactDiffeomorph m Ω,
          MapsTo φ.toCompactContDiffMap.extend Ω Ω := fun φ y hy ↦ by
        rw [φ.toCompactContDiffMap.extend_apply_of_mem hy]
        exact (φ ⟨y, hy⟩).property
      have hmaps_inv : ∀ φ : CompactDiffeomorph m Ω,
          MapsTo φ⁻¹.toCompactContDiffMap.extend Ω Ω := fun φ y hy ↦
        hmaps_fwd φ⁻¹ hy
      have hfderiv_right : ∀ (φ : CompactDiffeomorph m Ω) (x : Ω),
          (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val).comp
            (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω x.val) =
            ContinuousLinearMap.id ℝ E := by
        intro φ x
        have h1 : HasFDerivWithinAt φ.toCompactContDiffMap.extend
            (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val) Ω (φ⁻¹ x).val :=
          (φ.contDiffOn_extend_toFun.differentiableOn hm_ne _ (φ⁻¹ x).property).hasFDerivWithinAt
        have h2 : HasFDerivWithinAt φ⁻¹.toCompactContDiffMap.extend
            (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω x.val) Ω x.val :=
          (φ⁻¹.contDiffOn_extend_toFun.differentiableOn hm_ne _ x.property).hasFDerivWithinAt
        have h1' : HasFDerivWithinAt φ.toCompactContDiffMap.extend
            (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val) Ω
            (φ⁻¹.toCompactContDiffMap.extend x.val) := by
          simpa only [φ⁻¹.toCompactContDiffMap.extend_coe, toCompactContDiffMap_apply] using h1
        have hcomp := h1'.comp x.val h2 (hmaps_inv φ)
        have hid : EqOn (φ.toCompactContDiffMap.extend ∘ φ⁻¹.toCompactContDiffMap.extend)
            id Ω := fun y hy ↦ by
          change φ.toCompactContDiffMap.extend (φ⁻¹.toCompactContDiffMap.extend y) = y
          rw [φ⁻¹.toCompactContDiffMap.extend_apply_of_mem hy, toCompactContDiffMap_apply,
            φ.toCompactContDiffMap.extend_coe, toCompactContDiffMap_apply, inv_apply,
            apply_symm_apply]
        have hD := hcomp.fderivWithin (hΩu x.val x.property)
        rw [fderivWithin_congr hid (hid x.property), fderivWithin_id (hΩu x.val x.property)] at hD
        exact hD.symm
      have hfderiv_left : ∀ (φ : CompactDiffeomorph m Ω) (x : Ω),
          (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω x.val).comp
            (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val) =
            ContinuousLinearMap.id ℝ E := by
        intro φ x
        have h := hfderiv_right φ⁻¹ (φ⁻¹ x)
        simpa only [inv_inv, inv_apply, apply_symm_apply] using h
      have hfderiv_inv_eq : ∀ (φ : CompactDiffeomorph m Ω) (x : Ω),
          fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω x.val =
            ContinuousLinearMap.inverse
              (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val) := fun φ x ↦
        (ContinuousLinearMap.inverse_eq (hfderiv_right φ x) (hfderiv_left φ x)).symm
      have hfderiv_isInv : ∀ (φ : CompactDiffeomorph m Ω) (x : Ω),
          (fderivWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val).IsInvertible := fun φ x ↦
        ContinuousLinearMap.IsInvertible.of_inverse (hfderiv_right φ x) (hfderiv_left φ x)
      have harg_fwd : Tendsto
          (fun p : CompactDiffeomorph m Ω × Ω ↦ (p.1.toCompactContDiffMap, p.1⁻¹ p.2))
          (𝓝 φ₀ ×ˢ 𝓝 x₀) (𝓝 (φ₀.toCompactContDiffMap, φ₀⁻¹ x₀)) := by
        rw [← nhds_prod_eq]
        exact (((continuous_toCompactContDiffMap hΩ hΩu).comp continuous_fst).prodMk
          (continuous_inv_eval_diffeo hΩ hΩu)).tendsto (φ₀, x₀)
      have hcurry_eq : ∀ (φ : CompactDiffeomorph m Ω) (x : Ω),
          continuousMultilinearCurryFin1 ℝ E E
            (iteratedFDerivWithin ℝ 1 φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val) =
            fderivWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val := fun φ x ↦ by
        ext v
        exact iteratedFDerivWithin_one_apply (hΩu (φ⁻¹ x).val (φ⁻¹ x).property) (fun _ ↦ v)
      have hA_tendsto : Tendsto
          (fun p : CompactDiffeomorph m Ω × Ω ↦
            fderivWithin ℝ p.1⁻¹.toCompactContDiffMap.extend Ω p.2.val)
          (𝓝 φ₀ ×ˢ 𝓝 x₀)
          (𝓝 (fderivWithin ℝ φ₀⁻¹.toCompactContDiffMap.extend Ω x₀.val)) := by
        have hf1 : Tendsto
            (fun p : CompactDiffeomorph m Ω × Ω ↦
              fderivWithin ℝ p.1.toCompactContDiffMap.extend Ω (p.1⁻¹ p.2).val)
            (𝓝 φ₀ ×ˢ 𝓝 x₀)
            (𝓝 (fderivWithin ℝ φ₀.toCompactContDiffMap.extend Ω (φ₀⁻¹ x₀).val)) := by
          have h1 := tendsto_iteratedFDerivWithin_eval hΩ hΩu h1m_nat
            φ₀.toCompactContDiffMap (φ₀⁻¹ x₀)
          have h1' := ((continuousMultilinearCurryFin1 ℝ E E).continuous.tendsto _).comp
            (h1.comp harg_fwd)
          rw [hcurry_eq φ₀ x₀] at h1'
          exact h1'.congr fun p ↦ hcurry_eq p.1 p.2
        have hinv_cont : ContinuousAt ContinuousLinearMap.inverse
            (fderivWithin ℝ φ₀.toCompactContDiffMap.extend Ω (φ₀⁻¹ x₀).val) :=
          ((hfderiv_isInv φ₀ x₀).contDiffAt_map_inverse (n := 0)).continuousAt
        have hcomp := hinv_cont.tendsto.comp hf1
        rw [← hfderiv_inv_eq φ₀ x₀] at hcomp
        exact hcomp.congr fun p ↦ (hfderiv_inv_eq p.1 p.2).symm
      have htaylor_comp : ∀ (φ : CompactDiffeomorph m Ω) (x : Ω),
          (ftaylorSeriesWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω x.val).taylorComp
            (ftaylorSeriesWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val) (k + 1) =
            iteratedFDerivWithin ℝ (k + 1) (id : E → E) Ω (φ⁻¹ x).val := by
        intro φ x
        have h1 := iteratedFDerivWithin_comp (𝕜 := ℝ) (n := (m : ℕ∞ω))
          (φ⁻¹.contDiffOn_extend_toFun.contDiffWithinAt (hmaps_fwd φ (φ⁻¹ x).property))
          (φ.contDiffOn_extend_toFun.contDiffWithinAt (φ⁻¹ x).property)
          hΩu hΩu (φ⁻¹ x).property (hmaps_fwd φ) (mod_cast hkm)
        have hφx : φ.toCompactContDiffMap.extend (φ⁻¹ x).val = x.val := by
          rw [φ.toCompactContDiffMap.extend_coe, toCompactContDiffMap_apply]
          exact congrArg Subtype.val (φ.apply_symm_apply x)
        rw [hφx] at h1
        have hid : EqOn (φ⁻¹.toCompactContDiffMap.extend ∘ φ.toCompactContDiffMap.extend)
            id Ω := fun y hy ↦ by
          change φ⁻¹.toCompactContDiffMap.extend (φ.toCompactContDiffMap.extend y) = y
          rw [φ.toCompactContDiffMap.extend_apply_of_mem hy, toCompactContDiffMap_apply,
            φ⁻¹.toCompactContDiffMap.extend_coe, toCompactContDiffMap_apply, inv_apply,
            symm_apply_apply]
        rw [← h1]
        exact iteratedFDerivWithin_congr hid (φ⁻¹ x).property (k + 1)
      have hcomp_tendsto : Tendsto
          (fun p : CompactDiffeomorph m Ω × Ω ↦
            (ftaylorSeriesWithin ℝ p.1⁻¹.toCompactContDiffMap.extend Ω p.2.val).taylorComp
              (ftaylorSeriesWithin ℝ p.1.toCompactContDiffMap.extend Ω (p.1⁻¹ p.2).val) (k + 1))
          (𝓝 φ₀ ×ˢ 𝓝 x₀)
          (𝓝 ((ftaylorSeriesWithin ℝ φ₀⁻¹.toCompactContDiffMap.extend Ω x₀.val).taylorComp
            (ftaylorSeriesWithin ℝ φ₀.toCompactContDiffMap.extend Ω (φ₀⁻¹ x₀).val) (k + 1))) := by
        rw [htaylor_comp φ₀ x₀]
        have hid_cont : Continuous (fun y : Ω ↦
            iteratedFDerivWithin ℝ (k + 1) (id : E → E) Ω y.val) :=
          ((contDiff_id.contDiffOn : ContDiffOn ℝ (m : ℕ∞ω) (id : E → E) Ω)
            |>.continuousOn_iteratedFDerivWithin (mod_cast hkm) hΩu).comp_continuous
            continuous_subtypeVal (fun y ↦ y.property)
        have ht : Tendsto (fun p : CompactDiffeomorph m Ω × Ω ↦
            iteratedFDerivWithin ℝ (k + 1) (id : E → E) Ω (p.1⁻¹ p.2).val)
            (𝓝 φ₀ ×ˢ 𝓝 x₀)
            (𝓝 (iteratedFDerivWithin ℝ (k + 1) (id : E → E) Ω (φ₀⁻¹ x₀).val)) := by
          rw [← nhds_prod_eq]
          exact (hid_cont.comp (continuous_inv_eval_diffeo hΩ hΩu)).tendsto (φ₀, x₀)
        exact ht.congr fun p ↦ (htaylor_comp p.1 p.2).symm
      have hcurry_right : ∀ (φ : CompactDiffeomorph m Ω) (x : Ω),
          (continuousMultilinearCurryFin1 ℝ E E
            (ftaylorSeriesWithin ℝ φ.toCompactContDiffMap.extend Ω (φ⁻¹ x).val 1)).comp
            (fderivWithin ℝ φ⁻¹.toCompactContDiffMap.extend Ω x.val) =
            ContinuousLinearMap.id ℝ E := fun φ x ↦ by
        rw [ftaylorSeriesWithin, hcurry_eq φ x]
        exact hfderiv_right φ x
      refine Filter.Tendsto.of_taylorComp (Nat.zero_lt_succ k)
        (fun j _ hjk ↦ ih j hjk (le_trans (by exact_mod_cast le_of_lt hjk) hkm))
        (fun j _ hjk ↦ ?_) hcomp_tendsto hA_tendsto
        (Filter.Eventually.of_forall fun p ↦ hcurry_right p.1 p.2)
        (hcurry_right φ₀ x₀)
      have hjm : (j : ℕ∞) ≤ m := le_trans (by exact_mod_cast hjk) hkm
      exact (tendsto_iteratedFDerivWithin_eval hΩ hΩu hjm φ₀.toCompactContDiffMap (φ₀⁻¹ x₀)).comp
        harg_fwd

/-- `CompactDiffeomorph m Ω` equipped with `topology hΩ hΩu` is a topological group for any
compact `Ω` with `UniqueDiffOn ℝ Ω` in a real Banach space `E`. -/
theorem isTopologicalGroup [CompleteSpace E] {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @IsTopologicalGroup (CompactDiffeomorph m Ω) (topology hΩ hΩu) _ :=
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  { continuous_mul := continuous_mul hΩ hΩu
    continuous_inv := continuous_inv hΩ hΩu }

/-- The boundary-fixing subgroup `boundaryFixingSubgroup m Ω` is a topological group under the
subspace topology induced from `CompactDiffeomorph.topology hΩ hΩu`. -/
theorem isTopologicalGroup_boundaryFixingSubgroup [CompleteSpace E] {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @IsTopologicalGroup (boundaryFixingSubgroup m Ω)
      (@instTopologicalSpaceSubtype _ _ (topology hΩ hΩu)) _ := by
  let _ : TopologicalSpace (CompactDiffeomorph m Ω) := topology hΩ hΩu
  have _ : IsTopologicalGroup (CompactDiffeomorph m Ω) := isTopologicalGroup hΩ hΩu
  infer_instance

end TopologicalGroup

end CompactDiffeomorph

end LocallyConvex
