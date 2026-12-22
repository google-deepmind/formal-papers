/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic

import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.ConnectedComponent
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.KernelComp
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Weighted
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Smooth Group Representations, Smooth Group Cohomology, and Compact Haar Averaging

This module develops smooth linear representations of real Lie groups, their infinitesimal Lie
algebra representations and Lie module carriers, the smooth group cochain complex
`C^k_{\mathrm{sm}}(G; V) = C^\infty(G^k, V)` with its bar coboundary and cohomology, and
vanishing of degree-`1` smooth cohomology for compact Lie groups (including smooth parametric
families of `1`-cocycles) via Haar averaging.

## Main declarations

- `LieCohomology.SmoothRep`: smooth linear representations `ρ : G →* (V →L[ℝ] V)` with
  `SmoothRep.trivial`, `SmoothRep.comp`, `SmoothRep.contMDiff`, and `SmoothRep.contMDiff_eval`.
- `LieCohomology.SmoothRep.lieRep`, `LieCohomology.SmoothRep.lieRep_apply_eval`,
  `LieCohomology.SmoothRep.hasDerivAt_comp_lieExp`: infinitesimal Lie algebra representation
  obtained by differentiating `ρ` at the identity via the Lie algebra of units of `V →L[ℝ] V`.
- `LieCohomology.SmoothRep.LieModuleCarrier`, `LieCohomology.SmoothRep.equiv`,
  `LieCohomology.SmoothRep.equiv_lie`: `LeftInvariantDerivation I G`-module carrier on `V` ready to
  plug directly into `TauCeti.LieModule.Cohomology.cochainComplex`.
- `LieCohomology.SmoothCochain`, `LieCohomology.SmoothCochain.zeroEquiv`,
  `LieCohomology.SmoothCochain.oneEquiv`: smooth `k`-cochains `C^\infty(G^k, V)` with degree-`0` and
  degree-`1` identifications.
- `LieCohomology.faceZero`, `LieCohomology.faceMul`, `LieCohomology.faceLast`: smooth bar face maps
  on `Fin (k + 1) → G`.
- `LieCohomology.SmoothRep.coboundary`, `LieCohomology.SmoothRep.coboundary_coboundary`,
  `LieCohomology.SmoothRep.cochainComplex`, `LieCohomology.SmoothRep.cohomology`,
  `LieCohomology.SmoothRep.cocycles`, `LieCohomology.SmoothRep.coboundaries`,
  `LieCohomology.SmoothRep.cohomologyMk`, `LieCohomology.SmoothRep.cohomologyEquivQuotient`,
  `LieCohomology.SmoothRep.mem_cocycles_one_iff`,
  `LieCohomology.SmoothRep.mem_coboundaries_one_iff`: the smooth group cochain complex and its
  cohomology API.
- `LieCohomology.SmoothRep.exists_primitive_of_compact`,
  `LieCohomology.SmoothRep.subsingleton_cohomology_one_of_compact`,
  `LieCohomology.SmoothRep.exists_smooth_primitive_family_of_compact`: compact Haar averaging
  vanishing of smooth `1`-cocycles and smooth `1`-parameter families of `1`-cocycles.

## References

* Jun Jiang, *Deformations of crossed homomorphisms on Lie groups*, arXiv:2512.12973 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Function Manifold MeasureTheory TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace LieCohomology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Smooth linear representations and their infinitesimal Lie representations -/

section SmoothRepDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth linear representation of a Lie group `G` on a real normed space `V`: a continuous
linear representation `G →* (V →L[ℝ] V)` that is `C^∞` into the normed algebra `V →L[ℝ] V`. -/
structure SmoothRep where
  /-- The underlying continuous linear representation `G →* (V →L[ℝ] V)`. -/
  toContRep : ContRepresentation ℝ G V
  /-- Operator-norm smoothness of the representation `G → (V →L[ℝ] V)`. -/
  contMDiff_toFun : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ toContRep

end SmoothRepDef

namespace SmoothRep

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coercion of a smooth representation to its operator-valued map `G → (V →L[ℝ] V)`. -/
instance : FunLike (SmoothRep I G V) G (V →L[ℝ] V) where
  coe ρ := ρ.toContRep
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr 1; exact DFunLike.coe_injective h

/-- Smooth representations preserve the group identity and multiplication. -/
instance : MonoidHomClass (SmoothRep I G V) G (V →L[ℝ] V) where
  map_mul ρ := ρ.toContRep.toMonoidHom.map_mul
  map_one ρ := ρ.toContRep.toMonoidHom.map_one

@[simp, grind =]
theorem coe_mk (ρ : ContRepresentation ℝ G V) (hρ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ ρ) :
    ⇑(⟨ρ, hρ⟩ : SmoothRep I G V) = ρ := rfl

@[simp, grind =]
theorem toContRep_apply (ρ : SmoothRep I G V) (a : G) : ρ.toContRep a = ρ a := rfl

/-- Extensionality for `SmoothRep`: equal operator-valued maps determine equal smooth
representations. -/
@[ext]
theorem ext {ρ₁ ρ₂ : SmoothRep I G V} (h : ∀ a : G, ρ₁ a = ρ₂ a) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

/-- Operator-valued smoothness of a smooth linear representation. -/
theorem contMDiff (ρ : SmoothRep I G V) : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ ρ :=
  ρ.contMDiff_toFun

/-- Joint smoothness of the evaluation map `(a, v) ↦ ρ a v` on `G × V`. -/
theorem contMDiff_eval (ρ : SmoothRep I G V) :
    ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : G × V ↦ ρ p.1 p.2) :=
  (ρ.contMDiff.comp contMDiff_fst).clm_apply contMDiff_snd

/-- For a fixed vector `v : V`, the orbit map `a ↦ ρ a v` is `C^∞`. -/
theorem contMDiff_apply_vec (ρ : SmoothRep I G V) (v : V) :
    ContMDiff I 𝓘(ℝ, V) ∞ (fun a : G ↦ ρ a v) :=
  ρ.contMDiff.clm_apply contMDiff_const

/-- The trivial smooth linear representation sending every group element to `id : V →L[ℝ] V`. -/
@[expose] def trivial : SmoothRep I G V :=
  ⟨ContRepresentation.trivial ℝ G V, by
    change ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun _ : G ↦ (1 : V →L[ℝ] V))
    exact contMDiff_const⟩

@[simp, grind =]
theorem trivial_apply (a : G) : trivial (I := I) (G := G) (V := V) a = 1 := rfl

/-- Pullback of a smooth linear representation along a smooth group homomorphism. -/
@[expose] def comp {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ : Type*} [TopologicalSpace M₀] {I₀ : ModelWithCorners ℝ E₀ M₀}
    {G₀ : Type*} [TopologicalSpace G₀] [ChartedSpace M₀ G₀] [Group G₀]
    (ρ : SmoothRep I G V) (φ : ContMDiffMonoidMorphism I₀ I ∞ G₀ G) : SmoothRep I₀ G₀ V :=
  ⟨ρ.toContRep.restrict φ.toMonoidHom, ρ.contMDiff.comp φ.contMDiff_toFun⟩

@[simp, grind =]
theorem comp_apply {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ : Type*} [TopologicalSpace M₀] {I₀ : ModelWithCorners ℝ E₀ M₀}
    {G₀ : Type*} [TopologicalSpace G₀] [ChartedSpace M₀ G₀] [Group G₀]
    (ρ : SmoothRep I G V) (φ : ContMDiffMonoidMorphism I₀ I ∞ G₀ G) (a : G₀) :
    ρ.comp φ a = ρ (φ a) := rfl

/-- Type synonym on `V` carrying the `LeftInvariantDerivation I G`-module structure induced by
`ρ.lieRep`. -/
@[expose] def LieModuleCarrier (_ρ : SmoothRep I G V) : Type _ := V

/-- Additive group structure on `ρ.LieModuleCarrier` inherited from `V`. -/
instance (ρ : SmoothRep I G V) : AddCommGroup ρ.LieModuleCarrier := inferInstanceAs (AddCommGroup V)

/-- Real vector space structure on `ρ.LieModuleCarrier` inherited from `V`. -/
instance (ρ : SmoothRep I G V) : Module ℝ ρ.LieModuleCarrier := inferInstanceAs (Module ℝ V)

/-- Nontriviality of `ρ.LieModuleCarrier` inherited from `V`. -/
instance (ρ : SmoothRep I G V) [Nontrivial V] : Nontrivial ρ.LieModuleCarrier :=
  inferInstanceAs (Nontrivial V)

/-- Canonical `ℝ`-linear equivalence identifying `ρ.LieModuleCarrier` with `V`. -/
@[expose] def equiv (ρ : SmoothRep I G V) : ρ.LieModuleCarrier ≃ₗ[ℝ] V := LinearEquiv.refl ℝ V

theorem equiv_apply (ρ : SmoothRep I G V) (v : ρ.LieModuleCarrier) : ρ.equiv v = v := rfl

theorem equiv_symm_apply (ρ : SmoothRep I G V) (v : V) : ρ.equiv.symm v = v := rfl

end Basic

section LieRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private def toUnitHom [CompleteSpace V] (ρ : SmoothRep I G V) :
    ContMDiffMonoidMorphism I 𝓘(ℝ, V →L[ℝ] V) ∞ G (V →L[ℝ] V)ˣ where
  toFun a :=
    { val := ρ a
      inv := ρ a⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := Units.ext (map_one ρ)
  map_mul' a b := Units.ext (map_mul ρ a b)
  contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ρ.contMDiff

attribute [local instance 100] LieRing.ofAssociativeRing

private def lieRepCLM (ρ : SmoothRep I G V) :
    LeftInvariantDerivation I G →ₗ⁅ℝ⁆ (V →L[ℝ] V) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  unitsLieAlgebraLieEquiv.toLieHom.comp (lieMap (toUnitHom ρ))

/-- The infinitesimal Lie algebra representation `LeftInvariantDerivation I G →ₗ⁅ℝ⁆ Module.End ℝ V`
obtained by differentiating a smooth linear representation `ρ : SmoothRep I G V` at `1`. -/
def lieRep (ρ : SmoothRep I G V) : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ Module.End ℝ V where
  toFun X := (lieRepCLM ρ X).toLinearMap
  map_add' X Y := by ext v; exact (congrArg (fun T : V →L[ℝ] V ↦ T v) (map_add (lieRepCLM ρ) X Y))
  map_smul' r X := by ext v; exact (congrArg (fun T : V →L[ℝ] V ↦ T v) (map_smul (lieRepCLM ρ) r X))
  map_lie' {X Y} := by
    ext v
    change (lieRepCLM ρ ⁅X, Y⁆) v =
      (lieRepCLM ρ X) ((lieRepCLM ρ Y) v) - (lieRepCLM ρ Y) ((lieRepCLM ρ X) v)
    rw [(lieRepCLM ρ).map_lie, LieRing.of_associative_ring_bracket, sub_apply]; rfl

private lemma hasDerivAt_toFun_comp_lieExp_aux [T2Space G] (ρ : SmoothRep I G V)
    (X : LeftInvariantDerivation I G) :
    HasDerivAt (fun t : ℝ ↦ ρ (lieExp (I := I) (t • X))) (lieRepCLM ρ X) 0 := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let R := V →L[ℝ] V
  let θ₀ : R := lieRepCLM ρ X
  have hθ : θ₀ = unitsLieAlgebraEquiv (lieMap (toUnitHom ρ) X) := unitsLieAlgebraLieEquiv_apply _
  refine (TauCeti.hasDerivAt_expUnitHom_val_zero θ₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h1 : toUnitHom ρ (lieExp (I := I) (t • X)) =
      lieExp (I := 𝓘(ℝ, R)) (t • lieMap (toUnitHom ρ) X) := by
    simpa only [map_smul] using map_lieExp (toUnitHom ρ) (t • X)
  have h2 : lieExp (I := 𝓘(ℝ, R)) (t • lieMap (toUnitHom ρ) X) =
      TauCeti.expUnitHom θ₀ (Multiplicative.ofAdd t) := by
    have hm := DFunLike.congr_fun
      (oneParameterSubgroup_eq_expUnitHom (R := R) (lieMap (toUnitHom ρ) X))
      (Multiplicative.ofAdd t)
    rwa [oneParameterSubgroup_apply, ← hθ] at hm
  exact congrArg Units.val (h1.trans h2)

/-- Differentiating `t ↦ ρ (lieExp (t • X)) v` at `t = 0` yields `ρ.lieRep X v`. -/
theorem hasDerivAt_comp_lieExp (ρ : SmoothRep I G V)
    (X : LeftInvariantDerivation I G) (v : V) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun t : ℝ ↦ ρ (lieExp (I := I) (t • X)) v) (ρ.lieRep X v) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_toFun_comp_lieExp_aux ρ X)

/-- Computing `ρ.lieRep X v` via the manifold differential of `ρ : G → (V →L[ℝ] V)` at `1`. -/
theorem lieRep_apply (ρ : SmoothRep I G V) (X : LeftInvariantDerivation I G) (v : V) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ρ.lieRep X v =
      (show V →L[ℝ] V from
        mfderiv I 𝓘(ℝ, V →L[ℝ] V) ρ 1
          (pointDerivationEquivTangentSpace (I := I) 1
            BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) v := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let w : GroupLieAlgebra I G :=
    leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X
  have hw : w = pointDerivationEquivTangentSpace (I := I) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X) :=
    leftInvariantDerivationEquivGroupLieAlgebra_apply (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X
  have hmf : HasMFDerivAt I 𝓘(ℝ, V →L[ℝ] V) ρ 1 (mfderiv I 𝓘(ℝ, V →L[ℝ] V) ρ 1) :=
    (ρ.contMDiff.mdifferentiable (by simp) 1).hasMFDerivAt
  have hd_rhs := hmf.hasDerivAt_comp_mulInvariantExp_smul_zero w
  have hfun : (fun t : ℝ ↦ ρ (mulInvariantExp (I := I) (G := G) (t • w))) =
      fun t : ℝ ↦ ρ (lieExp (I := I) (t • X)) :=
    funext fun t ↦ by rw [lieExp_eq_mulInvariantExp, map_smul]
  rw [hfun] at hd_rhs
  have heq : lieRepCLM ρ X =
      (show V →L[ℝ] V from
        mfderiv I 𝓘(ℝ, V →L[ℝ] V) ρ 1
          (pointDerivationEquivTangentSpace (I := I) 1
            BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) :=
    ((hasDerivAt_toFun_comp_lieExp_aux ρ X).unique hd_rhs).trans
      (congrArg (fun z ↦ show V →L[ℝ] V from mfderiv I 𝓘(ℝ, V →L[ℝ] V) ρ 1 z) hw)
  exact congrArg (fun T : V →L[ℝ] V ↦ T v) heq

/-- Computing `ρ.lieRep X v` via the manifold differential of the orbit map `g ↦ ρ g v` at `1`. -/
theorem lieRep_apply_eval (ρ : SmoothRep I G V)
    (X : LeftInvariantDerivation I G) (v : V) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ρ.lieRep X v =
      (mfderiv I 𝓘(ℝ, V) (fun g : G ↦ ρ g v) 1
        (pointDerivationEquivTangentSpace (I := I) 1
          BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X)) : V) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let evalV := ContinuousLinearMap.apply ℝ V v
  have hcomp := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, V →L[ℝ] V)) (I'' := 𝓘(ℝ, V)) (1 : G)
    evalV.mdifferentiableAt (ρ.contMDiff.mdifferentiable (by simp) 1)
    (pointDerivationEquivTangentSpace (I := I) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))
  rw [evalV.hasMFDerivAt.mfderiv] at hcomp
  exact (ρ.lieRep_apply X v).trans hcomp.symm

/-- The infinitesimal Lie algebra representation of the trivial smooth representation vanishes. -/
@[simp]
theorem lieRep_trivial_apply (X : LeftInvariantDerivation I G) (v : V) :
    (trivial (I := I) (G := G) (V := V)).lieRep X v = 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact ((trivial (I := I) (G := G) (V := V)).hasDerivAt_comp_lieExp X v).unique
    (hasDerivAt_const (0 : ℝ) v)

/-- `LieRingModule` action of `LeftInvariantDerivation I G` on `ρ.LieModuleCarrier` given by
`ρ.lieRep`. -/
instance (ρ : SmoothRep I G V) :
    LieRingModule (LeftInvariantDerivation I G) ρ.LieModuleCarrier where
  bracket X v := ρ.equiv.symm (ρ.lieRep X (ρ.equiv v))
  add_lie X Y v := by simp [map_add]
  lie_add X v w := by simp [map_add]
  leibniz_lie X Y v := by
    have h := congrArg (fun f : Module.End ℝ V ↦ ρ.equiv.symm (f (ρ.equiv v)))
      (ρ.lieRep.map_lie (x := X) (y := Y))
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub] at h
    exact eq_add_of_sub_eq h.symm

/-- `ℝ`-linear Lie module structure on `ρ.LieModuleCarrier` for `LeftInvariantDerivation I G`. -/
instance (ρ : SmoothRep I G V) :
    LieModule ℝ (LeftInvariantDerivation I G) ρ.LieModuleCarrier where
  smul_lie r X v := by
    change ρ.equiv.symm (ρ.lieRep (r • X) (ρ.equiv v)) = r • ρ.equiv.symm (ρ.lieRep X (ρ.equiv v))
    simp [map_smul]
  lie_smul r X v := by
    change ρ.equiv.symm (ρ.lieRep X (r • ρ.equiv v)) = r • ρ.equiv.symm (ρ.lieRep X (ρ.equiv v))
    simp [map_smul]

@[simp]
theorem equiv_lie (ρ : SmoothRep I G V) (X : LeftInvariantDerivation I G)
    (v : ρ.LieModuleCarrier) : ρ.equiv ⁅X, v⁆ = ρ.lieRep X (ρ.equiv v) := rfl

@[simp]
theorem lie_equiv_symm (ρ : SmoothRep I G V) (X : LeftInvariantDerivation I G) (v : V) :
    ⁅X, ρ.equiv.symm v⁆ = ρ.equiv.symm (ρ.lieRep X v) := rfl

end LieRep

end SmoothRep

/-! ### 2. Smooth group cochains and simplicial face maps -/

section SmoothCochainDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  (G : Type*) [TopologicalSpace G] [ChartedSpace M G]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The space `C^k_{\mathrm{sm}}(G; V) = C^\infty(G^k, V)` of smooth `k`-cochains on `G` with
values in `V`. -/
abbrev SmoothCochain (k : ℕ) : Type _ :=
  C^∞⟮ModelWithCorners.pi (fun _ : Fin k ↦ I), (Fin k → G); 𝓘(ℝ, V), V⟯

end SmoothCochainDef

namespace SmoothCochain

section LowDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth `0`-cochains on `G` with values in `V` are linearly equivalent to `V` via evaluation on
the empty tuple `![]`. -/
@[expose] def zeroEquiv : SmoothCochain I G V 0 ≃ₗ[ℝ] V where
  toFun α := α ![]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ContMDiffMap.const v
  left_inv α := ContMDiffMap.ext fun a ↦ congrArg α (Subsingleton.elim ![] a)
  right_inv _ := rfl

@[simp, grind =]
theorem zeroEquiv_apply (α : SmoothCochain I G V 0) : zeroEquiv α = α ![] := rfl

@[simp, grind =]
theorem zeroEquiv_symm_apply (v : V) (a : Fin 0 → G) :
    (zeroEquiv (I := I) (G := G) (V := V)).symm v a = v := rfl

/-- Smooth `1`-cochains on `G` with values in `V` are linearly equivalent to `C^∞(G, V)`. -/
@[expose] def oneEquiv : SmoothCochain I G V 1 ≃ₗ[ℝ] C^∞⟮I, G; 𝓘(ℝ, V), V⟯ where
  toFun α :=
    ⟨fun a : G ↦ α ![a],
      α.contMDiff.comp (contMDiff_pi_iff.2 fun i ↦ by fin_cases i; exact contMDiff_id)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun a : Fin 1 → G ↦ f (a 0), f.contMDiff.comp contMDiff_apply⟩
  left_inv α := ContMDiffMap.ext fun a ↦ congrArg α (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := ContMDiffMap.ext fun _ ↦ rfl

@[simp, grind =] theorem oneEquiv_apply (α : SmoothCochain I G V 1) (a : G) :
    oneEquiv α a = α ![a] := rfl

@[simp, grind =] theorem oneEquiv_symm_apply (f : C^∞⟮I, G; 𝓘(ℝ, V), V⟯) (a : Fin 1 → G) :
    (oneEquiv (I := I) (G := G) (V := V)).symm f a = f (a 0) := rfl

end LowDegree

end SmoothCochain

section FaceMaps

variable {G : Type*}

/-- The `0`-th bar face map `Fin (k + 1) → G → Fin k → G`, dropping the first entry. -/
@[expose] def faceZero {k : ℕ} (a : Fin (k + 1) → G) : Fin k → G := Fin.tail a

@[simp, grind =] theorem faceZero_apply {k : ℕ} (a : Fin (k + 1) → G) (j : Fin k) :
    faceZero a j = a j.succ := rfl

/-- The last bar face map `Fin (k + 1) → G → Fin k → G`, dropping the final entry. -/
@[expose] def faceLast {k : ℕ} (a : Fin (k + 1) → G) : Fin k → G := Fin.init a

@[simp, grind =] theorem faceLast_apply {k : ℕ} (a : Fin (k + 1) → G) (j : Fin k) :
    faceLast a j = a j.castSucc := rfl

/-- The interior bar face map merging `a i.castSucc * a i.succ` at index `i : Fin k`. -/
@[expose] def faceMul [Mul G] {k : ℕ} (i : Fin k) (a : Fin (k + 1) → G) : Fin k → G :=
  fun j ↦ if j < i then a j.castSucc else if j = i then a j.castSucc * a j.succ else a j.succ

@[simp, grind =] theorem faceMul_apply_lt [Mul G] {k : ℕ} {i j : Fin k} (h : j < i)
    (a : Fin (k + 1) → G) : faceMul i a j = a j.castSucc := by simp [faceMul, h]

@[simp, grind =] theorem faceMul_apply_self [Mul G] {k : ℕ} (i : Fin k) (a : Fin (k + 1) → G) :
    faceMul i a i = a i.castSucc * a i.succ := by simp [faceMul]

@[simp, grind =] theorem faceMul_apply_gt [Mul G] {k : ℕ} {i j : Fin k} (h : i < j)
    (a : Fin (k + 1) → G) : faceMul i a j = a j.succ := by
  simp [faceMul, not_lt.mpr (le_of_lt h), ne_of_gt h]

private def face [Mul G] {k : ℕ} (r : Fin (k + 2)) (a : Fin (k + 1) → G) : Fin k → G :=
  fun j ↦ if j.val + 1 < r.val then a j.castSucc
    else if j.val + 1 = r.val then a j.castSucc * a j.succ else a j.succ

private lemma face_zero [Mul G] {k : ℕ} (a : Fin (k + 1) → G) :
    face (0 : Fin (k + 2)) a = faceZero a := funext fun j ↦ by simp [face, faceZero, Fin.tail]

private lemma face_succ_castSucc [Mul G] {k : ℕ} (i : Fin k) (a : Fin (k + 1) → G) :
    face i.succ.castSucc a = faceMul i a := by
  ext j
  simp only [face, faceMul, Fin.val_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff]
  split_ifs <;> first | rfl | exact absurd (Fin.ext ‹_›) ‹_› | omega

private lemma face_last [Mul G] {k : ℕ} (a : Fin (k + 1) → G) :
    face (Fin.last (k + 1)) a = faceLast a := funext fun j ↦ by
  have hlt : j.val + 1 < k + 1 := Nat.add_lt_add_right j.isLt 1
  simp [face, faceLast, Fin.init, hlt]

private lemma face_apply_zero_of_ne_zero [Mul G] {k : ℕ} (r : Fin (k + 2)) (hr : r ≠ 0)
    (a : Fin (k + 2) → G) : face r.succ a 0 = a 0 := by simp [face, hr]

private lemma face_apply_zero_succ_zero [Mul G] {k : ℕ} (a : Fin (k + 2) → G) :
    face (0 : Fin (k + 2)).succ a 0 = a 0 * a 1 := by simp [face]

private lemma face_comp_face [Semigroup G] {k : ℕ} {p q : Fin (k + 2)} (hpq : p ≤ q)
    (a : Fin (k + 2) → G) : face p (face q.succ a) = face q (face p.castSucc a) := by
  ext j
  have hpq' : p.val ≤ q.val := hpq
  dsimp only [face]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  all_goals simp only [Fin.val_castSucc, Fin.val_succ] at *
  all_goals try omega
  all_goals try rfl
  exact (mul_assoc _ _ _).symm

section SmoothFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  [TopologicalSpace G] [ChartedSpace M G]

/-- The `0`-th bar face map `faceZero` is `C^∞`. -/
theorem contMDiff_faceZero (k : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin (k + 1) ↦ I)
      (ModelWithCorners.pi fun _ : Fin k ↦ I) ∞ (faceZero (G := G) (k := k)) :=
  contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply

/-- The last bar face map `faceLast` is `C^∞`. -/
theorem contMDiff_faceLast (k : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin (k + 1) ↦ I)
      (ModelWithCorners.pi fun _ : Fin k ↦ I) ∞ (faceLast (G := G) (k := k)) :=
  contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply

private theorem contMDiff_face [Mul G] [ContMDiffMul I ∞ G] {k : ℕ} (r : Fin (k + 2)) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin (k + 1) ↦ I)
      (ModelWithCorners.pi fun _ : Fin k ↦ I) ∞ (face (G := G) r) :=
  contMDiff_pi_iff.2 fun j ↦ by
    dsimp only [face]
    split_ifs <;> first | exact contMDiff_apply | exact contMDiff_apply.mul contMDiff_apply

/-- Each interior bar face map `faceMul i` is `C^∞` when multiplication on `G` is `C^∞`. -/
theorem contMDiff_faceMul [Mul G] [ContMDiffMul I ∞ G] {k : ℕ} (i : Fin k) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin (k + 1) ↦ I)
      (ModelWithCorners.pi fun _ : Fin k ↦ I) ∞ (faceMul (G := G) i) := by
  simpa only [show faceMul (G := G) i = face i.succ.castSucc from
    funext fun a ↦ (face_succ_castSucc i a).symm] using contMDiff_face (I := I) i.succ.castSucc

end SmoothFaces

end FaceMaps

/-! ### 3. The smooth group cochain complex and cohomology -/

namespace SmoothRep

section Coboundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [ContMDiffMul I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def coboundaryTerm (ρ : SmoothRep I G V) (k : ℕ) (r : Fin (k + 2))
    (α : SmoothCochain I G V k) : SmoothCochain I G V (k + 1) :=
  if r = 0 then
    ⟨fun a ↦ ρ (a 0) (α (faceZero a)),
      (ρ.contMDiff.comp contMDiff_apply).clm_apply (α.contMDiff.comp (contMDiff_faceZero k))⟩
  else
    ⟨fun a ↦ α (face r a), α.contMDiff.comp (contMDiff_face r)⟩

private lemma coboundaryTerm_zero (ρ : SmoothRep I G V) (k : ℕ) (α : SmoothCochain I G V k)
    (a : Fin (k + 1) → G) : coboundaryTerm ρ k 0 α a = ρ (a 0) (α (faceZero a)) := by
  simp [coboundaryTerm]

private lemma coboundaryTerm_ne_zero (ρ : SmoothRep I G V) (k : ℕ) {r : Fin (k + 2)} (hr : r ≠ 0)
    (α : SmoothCochain I G V k) (a : Fin (k + 1) → G) :
    coboundaryTerm ρ k r α a = α (face r a) := by simp [coboundaryTerm, hr]

omit [Group G] [ContMDiffMul I ∞ G] in
private lemma smoothCochain_finset_sum_apply {ι : Type*} (s : Finset ι) {k : ℕ}
    (f : ι → SmoothCochain I G V k) (a : Fin k → G) :
    (∑ r ∈ s, f r) a = ∑ r ∈ s, f r a := by
  have h := congrFun (map_sum
    (ContMDiffMap.coeFnAddMonoidHom (I := ModelWithCorners.pi fun _ : Fin k ↦ I)
      (N := Fin k → G) (G := V) (I' := 𝓘(ℝ, V)) (n := ∞)) f s) a
  simpa only [ContMDiffMap.coeFnAddMonoidHom_apply, Finset.sum_apply] using h

/-- The smooth group coboundary operator
`∂_k : SmoothCochain I G V k →ₗ[ℝ] SmoothCochain I G V (k + 1)`. -/
def coboundary (ρ : SmoothRep I G V) (k : ℕ) :
    SmoothCochain I G V k →ₗ[ℝ] SmoothCochain I G V (k + 1) where
  toFun α := ∑ r : Fin (k + 2), (-1 : ℝ) ^ (r : ℕ) • coboundaryTerm ρ k r α
  map_add' α β := by
    ext a
    rw [ContMDiffMap.coe_add, Pi.add_apply, smoothCochain_finset_sum_apply,
      smoothCochain_finset_sum_apply, smoothCochain_finset_sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply]
    by_cases hr : r = 0
    · subst hr; simp [coboundaryTerm_zero, map_add, smul_add]
    · simp [coboundaryTerm_ne_zero _ _ hr, smul_add]
  map_smul' c α := by
    ext a
    rw [RingHom.id_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smoothCochain_finset_sum_apply,
      smoothCochain_finset_sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply]
    by_cases hr : r = 0
    · subst hr
      rw [coboundaryTerm_zero, coboundaryTerm_zero, ContMDiffMap.coe_smul, Pi.smul_apply,
        map_smul, smul_comm]
    · rw [coboundaryTerm_ne_zero _ _ hr, coboundaryTerm_ne_zero _ _ hr, ContMDiffMap.coe_smul,
        Pi.smul_apply, smul_comm]

private lemma coboundary_apply_sum (ρ : SmoothRep I G V) (k : ℕ)
    (α : SmoothCochain I G V k) (a : Fin (k + 1) → G) :
    ρ.coboundary k α a = ∑ r : Fin (k + 2), (-1 : ℝ) ^ (r : ℕ) • coboundaryTerm ρ k r α a := by
  change (∑ r : Fin (k + 2), (-1 : ℝ) ^ (r : ℕ) • coboundaryTerm ρ k r α) a = _
  rw [smoothCochain_finset_sum_apply]; rfl

/-- Explicit bar formula for the smooth group coboundary operator in every degree `k`. -/
theorem coboundary_apply (ρ : SmoothRep I G V) (k : ℕ)
    (α : SmoothCochain I G V k) (a : Fin (k + 1) → G) :
    ρ.coboundary k α a =
      ρ (a 0) (α (Fin.tail a))
      + ∑ i : Fin k, (-1 : ℝ) ^ (i.val + 1) • α (faceMul i a)
      + (-1 : ℝ) ^ (k + 1) • α (Fin.init a) := by
  rw [coboundary_apply_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    coboundaryTerm_ne_zero _ _ Fin.last_pos.ne', face_last,
    show (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) from rfl, coboundaryTerm_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_last, faceZero, faceLast]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : i.succ.castSucc ≠ (0 : Fin (k + 2)) := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  rw [coboundaryTerm_ne_zero _ _ hne, face_succ_castSucc]; simp

/-- Degree-`0` coboundary formula: `(∂_0 v)(a) = ρ a v - v`. -/
@[simp]
theorem coboundary_zero_apply (ρ : SmoothRep I G V) (v : V) (a : G) :
    ρ.coboundary 0 (SmoothCochain.zeroEquiv.symm v) ![a] = ρ a v - v := by
  rw [coboundary_apply]; simp [sub_eq_add_neg]

/-- Degree-`1` coboundary formula: `(∂_1 f)(a, b) = ρ a (f b) - f (a * b) + f a`. -/
@[simp]
theorem coboundary_one_apply (ρ : SmoothRep I G V) (f : C^∞⟮I, G; 𝓘(ℝ, V), V⟯) (a b : G) :
    ρ.coboundary 1 (SmoothCochain.oneEquiv.symm f) ![a, b] = ρ a (f b) - f (a * b) + f a := by
  rw [coboundary_apply]; simp [Fin.init, sub_eq_add_neg]

/-- For the trivial representation, the degree-`0` coboundary vanishes identically. -/
@[simp]
theorem coboundary_trivial_zero :
    (trivial (I := I) (G := G) (V := V)).coboundary 0 = 0 := by
  ext α a
  have ha : a = ![a 0] := funext fun i ↦ by fin_cases i; rfl
  have hα : α = SmoothCochain.zeroEquiv.symm (α ![]) :=
    (SmoothCochain.zeroEquiv.symm_apply_apply α).symm
  rw [ha, hα, coboundary_zero_apply]; simp

private def doubleTerm (ρ : SmoothRep I G V) (k : ℕ) (α : SmoothCochain I G V k)
    (a : Fin (k + 2) → G) (r : Fin (k + 3)) (t : Fin (k + 2)) : V :=
  if r = 0 then ρ (a 0) (coboundaryTerm ρ k t α (faceZero a))
  else coboundaryTerm ρ k t α (face r a)

private lemma doubleTerm_symm (ρ : SmoothRep I G V) (k : ℕ) (α : SmoothCochain I G V k)
    (a : Fin (k + 2) → G) {p q : Fin (k + 2)} (hpq : p ≤ q) :
    doubleTerm ρ k α a p.castSucc q = doubleTerm ρ k α a q.succ p := by
  by_cases hp : p = 0
  · subst hp
    have hpc : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := rfl
    by_cases hq : q = 0
    · subst hq
      simp only [doubleTerm, hpc, ↓reduceIte, Fin.succ_ne_zero, coboundaryTerm_zero]
      have hface : faceZero (face (0 : Fin (k + 2)).succ a) = faceZero (faceZero a) := by
        rw [← face_zero, ← face_zero, ← face_zero]
        exact face_comp_face (p := (0 : Fin (k + 2))) (q := (0 : Fin (k + 2))) le_rfl a
      rw [show faceZero a 0 = a 1 from rfl, face_apply_zero_succ_zero, hface, map_mul,
        mul_apply_eq_comp]
    · simp only [doubleTerm, hpc, ↓reduceIte, Fin.succ_ne_zero, coboundaryTerm_ne_zero _ _ hq,
        coboundaryTerm_zero]
      have hface : faceZero (face q.succ a) = face q (faceZero a) := by
        rw [← face_zero, ← face_zero]
        exact face_comp_face (p := (0 : Fin (k + 2))) (q := q) (Fin.zero_le q) a
      rw [face_apply_zero_of_ne_zero q hq a, hface]
  · have hq : q ≠ 0 := fun h ↦ hp (le_antisymm (h ▸ hpq) (Fin.zero_le p))
    have hpc : p.castSucc ≠ 0 := fun h ↦ hp (Fin.ext (by simpa using congrArg Fin.val h))
    simp only [doubleTerm, hpc, Fin.succ_ne_zero q, ↓reduceIte, coboundaryTerm_ne_zero _ _ hp,
      coboundaryTerm_ne_zero _ _ hq]
    exact congrArg α (face_comp_face hpq a).symm

/-- The smooth group coboundary squares to zero: `∂_{k + 1} (∂_k α) = 0`. -/
@[simp]
theorem coboundary_coboundary (ρ : SmoothRep I G V) (k : ℕ) (α : SmoothCochain I G V k) :
    ρ.coboundary (k + 1) (ρ.coboundary k α) = 0 := by
  ext a
  rw [coboundary_apply_sum]
  have hexp :
      ∑ r : Fin (k + 3), (-1 : ℝ) ^ (r : ℕ) • coboundaryTerm ρ (k + 1) r (ρ.coboundary k α) a =
        ∑ p : Fin (k + 3) × Fin (k + 2),
          (-1 : ℝ) ^ (p.1.val + p.2.val) • doubleTerm ρ k α a p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r = 0
    · subst hr
      rw [coboundaryTerm_zero, coboundary_apply_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [doubleTerm, map_smul, smul_smul]
    · rw [coboundaryTerm_ne_zero _ _ hr, coboundary_apply_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [doubleTerm, hr, smul_smul, pow_add]
  rw [hexp]
  let f : Fin (k + 3) × Fin (k + 2) → V :=
    fun p ↦ (-1 : ℝ) ^ (p.1.val + p.2.val) • doubleTerm ρ k α a p.1 p.2
  change ∑ p : Fin (k + 3) × Fin (k + 2), f p = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (k + 3) × Fin (k + 2) ↦ p.1.val ≤ p.2.val)]
  have hcancel :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) ↦ ¬ p.1.val ≤ p.2.val), f p =
        - ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) ↦ p.1.val ≤
          p.2.val), f p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij
      (fun p : Fin (k + 3) × Fin (k + 2) ↦ (p.2.castSucc, ⟨p.1.val - 1, by omega⟩))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.val_castSucc] at hp ⊢
        omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp₁ hp₂
        have h1 := congrArg (fun x : Fin (k + 3) × Fin (k + 2) ↦ x.1.val) h
        have h2 := congrArg (fun x : Fin (k + 3) × Fin (k + 2) ↦ x.2.val) h
        simp only [Fin.val_castSucc] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun q hq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_,
          Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Fin.val_succ]
        omega)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
        let q : Fin (k + 2) := ⟨p.1.val - 1, by omega⟩
        have hp1 : p.1 = q.succ := Fin.ext (by simp [q]; omega)
        have hterm : doubleTerm ρ k α a p.1 p.2 = doubleTerm ρ k α a p.2.castSucc q := by
          rw [hp1]; exact (doubleTerm_symm ρ k α a (by change p.2.val ≤ p.1.val - 1; omega)).symm
        have hexp' : (-1 : ℝ) ^ (p.1.val + p.2.val) = -((-1 : ℝ) ^ (p.2.castSucc.val + q.val)) := by
          simp only [Fin.val_castSucc, q]
          rw [show p.1.val + p.2.val = p.2.val + (p.1.val - 1) + 1 by omega, pow_succ]; ring
        change (-1 : ℝ) ^ (p.1.val + p.2.val) • doubleTerm ρ k α a p.1 p.2 =
          -((-1 : ℝ) ^ (p.2.castSucc.val + q.val) • doubleTerm ρ k α a p.2.castSucc q)
        rw [hterm, hexp', neg_smul])
  rw [hcancel, add_neg_cancel]

/-- Composition of consecutive smooth group coboundaries vanishes. -/
theorem coboundary_comp_coboundary (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.coboundary (k + 1) ∘ₗ ρ.coboundary k = 0 := LinearMap.ext (ρ.coboundary_coboundary k)

/-! ### 4. Cochain complex, cocycles, coboundaries, and cohomology -/

/-- The smooth group cochain complex `C^*_{\mathrm{sm}}(G; V)` of a smooth linear representation
`ρ : SmoothRep I G V` as a `CochainComplex (ModuleCat ℝ) ℕ`. -/
@[expose] def cochainComplex (ρ : SmoothRep I G V) : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of ℝ (SmoothCochain I G V k))
    (fun k ↦ ModuleCat.ofHom (ρ.coboundary k))
    (fun k ↦ ModuleCat.hom_ext (ρ.coboundary_comp_coboundary k))

@[simp]
theorem cochainComplex_X (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.cochainComplex.X k = ModuleCat.of ℝ (SmoothCochain I G V k) := rfl

@[simp]
theorem cochainComplex_d_succ (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.cochainComplex.d k (k + 1) = ModuleCat.ofHom (ρ.coboundary k) := by simp [cochainComplex]

/-- The `k`-th smooth group cohomology `H^k_{\mathrm{sm}}(G; V)` of a smooth linear
representation `ρ : SmoothRep I G V`. -/
abbrev cohomology (ρ : SmoothRep I G V) (k : ℕ) : ModuleCat ℝ :=
  ρ.cochainComplex.homology k

/-- The submodule `Z^k_{\mathrm{sm}}(G; V) = \ker(\partial_k)` of smooth `k`-cocycles. -/
@[expose] def cocycles (ρ : SmoothRep I G V) (k : ℕ) : Submodule ℝ (SmoothCochain I G V k) :=
  LinearMap.ker (ρ.coboundary k)

@[simp]
theorem mem_cocycles_iff (ρ : SmoothRep I G V) (k : ℕ) (α : SmoothCochain I G V k) :
    α ∈ ρ.cocycles k ↔ ρ.coboundary k α = 0 := LinearMap.mem_ker

/-- The submodule `B^k_{\mathrm{sm}}(G; V)` of smooth `k`-coboundaries (`⊥` in degree `0`, and
`\mathrm{im}(\partial_m)` in degree `m + 1`). -/
@[expose] def coboundaries (ρ : SmoothRep I G V) : (k : ℕ) → Submodule ℝ (SmoothCochain I G V k)
  | 0 => ⊥
  | m + 1 => LinearMap.range (ρ.coboundary m)

@[simp] theorem coboundaries_zero (ρ : SmoothRep I G V) : ρ.coboundaries 0 = ⊥ := rfl

@[simp] theorem coboundaries_succ (ρ : SmoothRep I G V) (m : ℕ) :
    ρ.coboundaries (m + 1) = LinearMap.range (ρ.coboundary m) := rfl

/-- Every smooth coboundary is a smooth cocycle. -/
theorem coboundaries_le_cocycles (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.coboundaries k ≤ ρ.cocycles k := by
  cases k with
  | zero => exact bot_le
  | succ m => exact LinearMap.range_le_ker_iff.mpr (ρ.coboundary_comp_coboundary m)

private def cochainComplexXIso (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.cochainComplex.X k ≅ ModuleCat.of ℝ (SmoothCochain I G V k) := Iso.refl _

private lemma cochainComplex_d_comm (ρ : SmoothRep I G V) (k : ℕ) :
    ρ.cochainComplex.d k (k + 1) ≫ (cochainComplexXIso ρ (k + 1)).hom =
      (cochainComplexXIso ρ k).hom ≫ ModuleCat.ofHom (ρ.coboundary k) := by
  simp [cochainComplexXIso]

private lemma mem_cocycles_iff_d_inv (ρ : SmoothRep I G V) (k : ℕ) (α : SmoothCochain I G V k) :
    α ∈ ρ.cocycles k ↔ ρ.cochainComplex.d k (k + 1) ((cochainComplexXIso ρ k).inv α) = 0 := by
  rw [mem_cocycles_iff,
    ρ.cochainComplex.moduleCat_d_inv_eq_zero_iff ρ.coboundary (cochainComplex_d_comm ρ)]

private lemma mem_coboundaries_iff_exists_d (ρ : SmoothRep I G V) (k : ℕ)
    (α : SmoothCochain I G V k) :
    α ∈ ρ.coboundaries k ↔
      ∃ y : ρ.cochainComplex.X ((ComplexShape.up ℕ).prev k),
        ρ.cochainComplex.d ((ComplexShape.up ℕ).prev k) k y = (cochainComplexXIso ρ k).inv α :=
  ρ.cochainComplex.moduleCat_mem_iff_exists_d_eq_inv ρ.coboundaries ρ.coboundary
    (cochainComplex_d_comm ρ) ρ.coboundaries_zero ρ.coboundaries_succ k α

/-- The canonical quotient-class map sending a smooth `k`-cocycle to its cohomology class in
`ρ.cohomology k`. -/
def cohomologyMk (ρ : SmoothRep I G V) (k : ℕ) : ρ.cocycles k →ₗ[ℝ] ρ.cohomology k :=
  ρ.cochainComplex.moduleCatCohomologyClassOfIso (SmoothCochain I G V) ρ.cocycles
    (cochainComplexXIso ρ) (mem_cocycles_iff_d_inv ρ) k

/-- Every smooth cohomology class is represented by a smooth cocycle. -/
theorem cohomologyMk_surjective (ρ : SmoothRep I G V) (k : ℕ) :
    Function.Surjective (ρ.cohomologyMk k) :=
  ρ.cochainComplex.moduleCatCohomologyClassOfIso_surjective (SmoothCochain I G V) ρ.cocycles
    (cochainComplexXIso ρ) (mem_cocycles_iff_d_inv ρ) k

/-- A smooth `k`-cocycle represents the zero cohomology class iff it is a smooth coboundary. -/
@[simp] theorem cohomologyMk_eq_zero_iff (ρ : SmoothRep I G V) (k : ℕ) (z : ρ.cocycles k) :
    ρ.cohomologyMk k z = 0 ↔ z.val ∈ ρ.coboundaries k :=
  ρ.cochainComplex.moduleCatCohomologyClassOfIso_eq_zero_iff (SmoothCochain I G V) ρ.cocycles
    ρ.coboundaries (cochainComplexXIso ρ) (mem_cocycles_iff_d_inv ρ)
    (mem_coboundaries_iff_exists_d ρ) k z

/-- Two smooth `k`-cocycles represent the same cohomology class iff their difference is a
coboundary. -/
theorem cohomologyMk_eq_iff (ρ : SmoothRep I G V) (k : ℕ) (z w : ρ.cocycles k) :
    ρ.cohomologyMk k z = ρ.cohomologyMk k w ↔ (z - w).val ∈ ρ.coboundaries k :=
  ρ.cochainComplex.moduleCatCohomologyClassOfIso_eq_iff (SmoothCochain I G V) ρ.cocycles
    ρ.coboundaries (cochainComplexXIso ρ) (mem_cocycles_iff_d_inv ρ)
    (mem_coboundaries_iff_exists_d ρ) k z w

/-- The kernel of `ρ.cohomologyMk k` is the submodule of coboundaries inside cocycles. -/
theorem ker_cohomologyMk (ρ : SmoothRep I G V) (k : ℕ) :
    LinearMap.ker (ρ.cohomologyMk k) = (ρ.coboundaries k).comap (ρ.cocycles k).subtype :=
  Submodule.ext (ρ.cohomologyMk_eq_zero_iff k)

/-- Canonical `ℝ`-linear equivalence identifying `ρ.cohomology k` with the quotient
`Z^k_{\mathrm{sm}}(G; V) / B^k_{\mathrm{sm}}(G; V)`. -/
def cohomologyEquivQuotient (ρ : SmoothRep I G V) (k : ℕ) :
    (ρ.cohomology k : Type _) ≃ₗ[ℝ]
      (ρ.cocycles k ⧸ (ρ.coboundaries k).comap (ρ.cocycles k).subtype) :=
  ((ρ.cohomologyMk k).quotKerEquivOfSurjective (ρ.cohomologyMk_surjective k)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ρ.ker_cohomologyMk k))

@[simp] theorem cohomologyEquivQuotient_cohomologyMk (ρ : SmoothRep I G V) (k : ℕ)
    (z : ρ.cocycles k) : ρ.cohomologyEquivQuotient k (ρ.cohomologyMk k z) =
      Submodule.Quotient.mk z := by simp [cohomologyEquivQuotient]

@[simp] theorem cohomologyEquivQuotient_symm_mk (ρ : SmoothRep I G V) (k : ℕ) (z : ρ.cocycles k) :
    (ρ.cohomologyEquivQuotient k).symm (Submodule.Quotient.mk z) = ρ.cohomologyMk k z := by
  rw [← cohomologyEquivQuotient_cohomologyMk, LinearEquiv.symm_apply_apply]

/-- A smooth `0`-cochain is a cocycle iff its value is `G`-invariant. -/
theorem mem_cocycles_zero_iff (ρ : SmoothRep I G V) (α : SmoothCochain I G V 0) :
    α ∈ ρ.cocycles 0 ↔ ∀ a : G, ρ a (α ![]) = α ![] := by
  rw [mem_cocycles_iff]
  have hα : α = SmoothCochain.zeroEquiv.symm (α ![]) :=
    (SmoothCochain.zeroEquiv.symm_apply_apply α).symm
  refine ⟨fun h a ↦ ?_, fun h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · have ha := congrArg (fun f : SmoothCochain I G V 1 ↦ f ![a]) h
    rw [hα, coboundary_zero_apply] at ha; exact sub_eq_zero.mp ha
  · have hx : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hx, hα, coboundary_zero_apply, h (x 0), sub_self]; rfl

/-- Characterization of smooth `1`-cocycles:
`α ∈ ρ.cocycles 1 ↔ ∀ a b, α ![a * b] = α ![a] + ρ a (α ![b])`. -/
theorem mem_cocycles_one_iff (ρ : SmoothRep I G V) (α : SmoothCochain I G V 1) :
    α ∈ ρ.cocycles 1 ↔ ∀ a b : G, α ![a * b] = α ![a] + ρ a (α ![b]) := by
  rw [mem_cocycles_iff]
  have hα : α = SmoothCochain.oneEquiv.symm (SmoothCochain.oneEquiv α) :=
    (SmoothCochain.oneEquiv.symm_apply_apply α).symm
  refine ⟨fun h a b ↦ ?_, fun h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · have hab := congrArg (fun f : SmoothCochain I G V 2 ↦ f ![a, b]) h
    rw [hα, coboundary_one_apply] at hab
    simp only [SmoothCochain.oneEquiv_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hab
    have hsub : ρ a (α ![b]) + α ![a] - α ![a * b] = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hab
    rw [add_comm]; exact (sub_eq_zero.mp hsub).symm
  · have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx, hα, coboundary_one_apply]
    simp only [SmoothCochain.oneEquiv_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    rw [h (x 0) (x 1)]; abel

/-- Characterization of smooth `1`-coboundaries:
`α ∈ ρ.coboundaries 1 ↔ ∃ v : V, ∀ a, α ![a] = ρ a v - v`. -/
theorem mem_coboundaries_one_iff (ρ : SmoothRep I G V) (α : SmoothCochain I G V 1) :
    α ∈ ρ.coboundaries 1 ↔ ∃ v : V, ∀ a : G, α ![a] = ρ a v - v := by
  rw [coboundaries_succ, LinearMap.mem_range]
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨β ![], fun a ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨SmoothCochain.zeroEquiv.symm v, ?_⟩⟩
  · rw [← hβ, (SmoothCochain.zeroEquiv.symm_apply_apply β).symm]; exact ρ.coboundary_zero_apply _ a
  · ext x
    have hx : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hx, coboundary_zero_apply, hv (x 0)]

end Coboundary

/-! ### 5. Compact Haar averaging and smooth primitive vanishing -/

section CompactVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private lemma haar_avg_primitive [MeasurableSpace G] [BorelSpace G]
    (ρ : SmoothRep I G V) (f : G → V) (hf : Continuous f)
    (hcoc : ∀ a b : G, f (a * b) = f a + ρ a (f b)) (a : G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let μ : Measure G := TauCeti.haarProb G
    ρ a (-∫ b, f b ∂μ) - (-∫ b, f b ∂μ) = f a := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let μ : Measure G := TauCeti.haarProb G
  have hint : Integrable f μ :=
    integrableOn_univ.1 (hf.continuousOn.integrableOn_compact isCompact_univ)
  have hint_act : Integrable (fun b : G ↦ ρ a (f b)) μ :=
    integrableOn_univ.1
      (((ρ a).continuous.comp hf).continuousOn.integrableOn_compact isCompact_univ)
  have heq : ∫ b, f b ∂μ = f a + ρ a (∫ b, f b ∂μ) := by
    calc
      ∫ b, f b ∂μ = ∫ b, f (a * b) ∂μ := (integral_mul_left_eq_self f a).symm
      _ = ∫ b, (f a + ρ a (f b)) ∂μ := integral_congr_ae (Filter.Eventually.of_forall (hcoc a))
      _ = (∫ _ : G, f a ∂μ) + ∫ b, ρ a (f b) ∂μ := integral_add (integrable_const (f a)) hint_act
      _ = f a + ρ a (∫ b, f b ∂μ) := by rw [integral_const, (ρ a).integral_comp_comm hint]; simp
  calc
    ρ a (-∫ b, f b ∂μ) - (-∫ b, f b ∂μ) = (∫ b, f b ∂μ) - ρ a (∫ b, f b ∂μ) := by
      rw [map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    _ = f a := sub_eq_of_eq_add heq

/-- **Compact Haar averaging vanishing for smooth `1`-cocycles.** On a compact smooth Lie group `G`
with Banach-space coefficients `V`, every smooth `1`-cocycle `c ∈ ρ.cocycles 1` is a coboundary
`ρ.coboundary 0 (SmoothCochain.zeroEquiv.symm v) = c`. -/
theorem exists_primitive_of_compact (ρ : SmoothRep I G V) {c : SmoothCochain I G V 1}
    (hc : c ∈ ρ.cocycles 1) :
    ∃ v : V, ρ.coboundary 0 (SmoothCochain.zeroEquiv.symm v) = c := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := TauCeti.haarProb G
  refine ⟨-∫ b, c ![b] ∂μ, ContMDiffMap.ext fun x ↦ ?_⟩
  have hx : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hx, coboundary_zero_apply]
  exact haar_avg_primitive ρ (fun a ↦ c ![a]) (SmoothCochain.oneEquiv c).contMDiff.continuous
    ((ρ.mem_cocycles_one_iff c).mp hc) (x 0)

/-- The first smooth group cohomology of a compact smooth Lie group with Banach-space coefficients
vanishes. -/
theorem subsingleton_cohomology_one_of_compact (ρ : SmoothRep I G V) :
    Subsingleton (ρ.cohomology 1) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨z, rfl⟩ := ρ.cohomologyMk_surjective 1 x
  rw [ρ.cohomologyMk_eq_zero_iff 1 z, ρ.coboundaries_succ 0, LinearMap.mem_range]
  obtain ⟨v, hv⟩ := ρ.exists_primitive_of_compact z.property
  exact ⟨SmoothCochain.zeroEquiv.symm v, hv⟩

/-- **Smooth parametric compact Haar averaging.** For a compact smooth Lie group `G`, a Banach
space `V`, a family of smooth representations `ρ : ℝ → SmoothRep I G V`, and a jointly `C^∞` family
of `1`-cocycles `c : ℝ → G → V`, Haar averaging yields a `C^∞` map `κ : ℝ → V` such that
`ρ s a (κ s) - κ s = c s a` for all `s : ℝ` and `a : G`. -/
theorem exists_smooth_primitive_family_of_compact (ρ : ℝ → SmoothRep I G V) (c : ℝ → G → V)
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry c))
    (hcoc : ∀ s : ℝ, ∀ a b : G, c s (a * b) = c s a + ρ s a (c s b)) :
    ∃ κ : ℝ → V, ContDiff ℝ ∞ κ ∧ ∀ s : ℝ, ∀ a : G, ρ s a (κ s) - κ s = c s a := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := TauCeti.haarProb G
  refine ⟨fun s ↦ -∫ b, c s b ∂μ, ?_, fun s a ↦ haar_avg_primitive (ρ s) (c s)
    (hc.continuous.comp (continuous_const.prodMk continuous_id)) (hcoc s) a⟩
  exact (contMDiff_iff_contDiff.mp
    (ContMDiff.parametric_integral (I := 𝓘(ℝ, ℝ)) (J := I) (μ := μ) (n := (⊤ : ℕ∞)) hc)).neg

end CompactVanishing

end SmoothRep

end LieCohomology
