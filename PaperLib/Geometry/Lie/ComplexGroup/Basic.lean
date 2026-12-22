/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
public import TauCeti.Geometry.Lie.Tangent.RestrictScalars
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Analytic

import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Foundations of Finite-Dimensional Complex Lie Groups

This module develops foundational infrastructure for finite-dimensional complex Lie groups
`[LieGroup 𝓘(ℂ, E) ω G]` over `TauCeti.Geometry.Lie` and `TauCeti.Geometry.Manifold.Complex`
under standard Lean axioms:

1. **Realification & Topology**: canonical real Lie group structure via scalar restriction,
   automatic complex analyticity (`C^ω`), Hausdorffness, and local compactness of
   finite-dimensional complex Lie groups.
2. **Complex Exponential & Holomorphicity**: the complex exponential map `LieGroup.complexLieExp`
   from `GroupLieAlgebra 𝓘(ℂ, E) G` to `G`, its holomorphicity (`MDifferentiable`), local
   biholomorphism at zero, automatic holomorphicity of homomorphisms holomorphic at the
   identity, and holomorphicity of `LieGroup.adjointRepComplex`.

## Main declarations

* `LieGroup.lieGroup_real_omega`, `LieGroup.lieGroup_real_infty`,
  `LieGroup.lieGroup_complex_omega_of_ne_zero`, `LieGroup.t2Space_of_complexLieGroup`,
  `LieGroup.locallyCompactSpace_of_complexLieGroup`.
* `LieGroup.realificationDerivationEquiv`, `LieGroup.complexLieExp`,
  `LieGroup.mdifferentiable_complexLieExp`, `LieGroup.isLocalDiffeomorphAt_complexLieExp_zero`.
* `LieGroup.mdifferentiable_of_mdifferentiableAt_one`,
  `LieGroup.mdifferentiable_adjointContinuousLinearMap_complex`,
  `LieGroup.adjointRepComplex`, `LieGroup.mdifferentiable_adjointRepComplex`.

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Manifold Set Topology TauCeti.Lie
open scoped ContDiff Manifold Pointwise Topology

noncomputable section

universe u v w

namespace LieGroup

/-! ### 1. Realification and topology -/

section Realification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- A complex Lie group restricts to a real Lie group of the same smoothness on the same carrier
and charts. -/
theorem lieGroup_real_omega {n : ℕ∞ω} [LieGroup 𝓘(ℂ, E) n G] : LieGroup 𝓘(ℝ, E) n G :=
  LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ (M := G)

/-- A complex analytic Lie group restricts to a real `C^∞` Lie group on the same carrier and
charts. -/
theorem lieGroup_real_infty [LieGroup 𝓘(ℂ, E) ω G] : LieGroup 𝓘(ℝ, E) ∞ G :=
  let _ := lieGroup_real_omega (E := E) (n := ω) (G := G)
  LieGroup.of_le le_top

/-- A complex Lie group of class `C^m` for `m ≠ 0` modeled on a finite-dimensional complex normed
space is complex analytic (`C^ω`). -/
theorem lieGroup_complex_omega_of_ne_zero [FiniteDimensional ℂ E] {m : ℕ∞ω} (hm : m ≠ 0)
    [LieGroup 𝓘(ℂ, E) m G] : LieGroup 𝓘(ℂ, E) ω G := by
  let _ : IsManifold 𝓘(ℂ, E) 1 G := IsManifold.of_ne_zero 1 hm inferInstance
  let _ : IsManifold 𝓘(ℂ, E) ω G := IsManifold.of_ne_zero ω hm inferInstance
  have hmul : MDifferentiable (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) (fun p : G × G ↦ p.1 * p.2) :=
    (contMDiff_mul (I := 𝓘(ℂ, E)) (n := m)).mdifferentiable hm
  have hinv : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ x⁻¹) :=
    (_root_.contMDiff_inv 𝓘(ℂ, E) m).mdifferentiable hm
  exact { contMDiff_mul := hmul.contMDiff, contMDiff_inv := hinv.contMDiff }

/-- A complex Lie group modeled on a complex normed space is Hausdorff. -/
theorem t2Space_of_complexLieGroup {n : ℕ∞ω} [LieGroup 𝓘(ℂ, E) n G] : T2Space G :=
  𝓘(ℂ, E).t2Space_of_lieGroup n

omit [Group G] in
/-- A space charted on a finite-dimensional complex normed space is locally compact. -/
theorem locallyCompactSpace_of_complexLieGroup [FiniteDimensional ℂ E] :
    LocallyCompactSpace G := by
  let _ : LocallyCompactSpace E := inferInstance
  exact ChartedSpace.locallyCompactSpace E G

end Realification

/-! ### 2. Complex exponential and holomorphicity -/

/-- A map between complex manifolds that is real `C^1` at `x` and whose real derivative at `x`
commutes with multiplication by `i` is complex differentiable at `x`. -/
theorem mdifferentiableAt_of_real_map_I
    {E₁ E₂ M₁ M₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    {f : M₁ → M₂} {x : M₁}
    (hf : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x)
    (hI : ∀ v : E₁,
      (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x : E₁ →L[ℝ] E₂) (Complex.I • v) =
        Complex.I • (show E₂ from
          (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x : E₁ →L[ℝ] E₂) v)) :
    MDifferentiableAt 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) f x := by
  let g' : E₁ →L[ℝ] E₂ := mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x
  let f' : E₁ →L[ℂ] E₂ := g'.complexOfMapISmul hI
  have hres : HasMFDerivAt (𝓘(ℂ, E₁).restrictScalars ℝ) (𝓘(ℂ, E₂).restrictScalars ℝ) f x
      (f'.restrictScalarsTangent ℝ) := by
    rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars,
      ContinuousLinearMap.restrictScalarsTangent_modelWithCornersSelf,
      g'.restrictScalars_complexOfMapISmul hI]
    exact hf.hasMFDerivAt
  exact (hres.of_restrictScalars ℝ).mdifferentiableAt

private lemma oneSubExpNegDivSelf_comp_clm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (T J : A) (hTJ : T * J = J * T) :
    oneSubExpNegDivSelf ℝ T * J = J * oneSubExpNegDivSelf ℝ T := by
  rw [oneSubExpNegDivSelf_eq_tsum]
  have hs := summable_oneSubExpNegDivSelf (𝕂 := ℝ) T
  have h1 : (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • (-T) ^ n) * J =
      ∑' n : ℕ, (((n + 1).factorial⁻¹ : ℝ) • (-T) ^ n) * J :=
    (hs.tsum_mul_right J).symm
  have h2 : J * (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • (-T) ^ n) =
      ∑' n : ℕ, J * (((n + 1).factorial⁻¹ : ℝ) • (-T) ^ n) :=
    (hs.tsum_mul_left J).symm
  rw [h1, h2]
  congr 1
  funext n
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  have hneg : (-T) * J = J * (-T) := by simp [hTJ]
  exact Commute.pow_left hneg n

/-- A homomorphism between complex Lie groups that is complex differentiable at the identity is
holomorphic everywhere. -/
theorem mdifferentiable_of_mdifferentiableAt_one
    {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    {F : Type*} [FunLike F G G'] [MonoidHomClass F G G'] (f : F)
    (hf_one : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f 1) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f := by
  intro g
  let φ : G → G := fun x ↦ g⁻¹ * x
  let ψ : G' → G' := fun y ↦ f g * y
  have hcomp : (f : G → G') = ψ ∘ f ∘ φ := by
    ext x
    simp [ψ, φ, map_mul, map_inv]
  have hφ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) φ g :=
    (contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ω) (a := g⁻¹)).mdifferentiable (by simp) g
  have hψ : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E') ψ (f (φ g)) :=
    (contMDiff_mul_left (I := 𝓘(ℂ, E')) (n := ω) (a := f g)).mdifferentiable (by simp) _
  have h1 : φ g = 1 := by simp [φ]
  have hf' : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f (φ g) := h1 ▸ hf_one
  rw [hcomp]
  exact hψ.comp g (hf'.comp g hφ)

section ComplexExp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]

/-- The canonical real-linear equivalence from `GroupLieAlgebra 𝓘(ℂ, E) G` to
`LeftInvariantDerivation 𝓘(ℝ, E) G`. -/
def realificationDerivationEquiv :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
    GroupLieAlgebra 𝓘(ℂ, E) G ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let r : GroupLieAlgebra 𝓘(ℂ, E) G ≃ₗ[ℝ] RestrictScalars ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
    { toFun := (RestrictScalars.addEquiv ℝ ℂ _).symm
      invFun := RestrictScalars.addEquiv ℝ ℂ _
      left_inv := (RestrictScalars.addEquiv ℝ ℂ _).right_inv
      right_inv := (RestrictScalars.addEquiv ℝ ℂ _).left_inv
      map_add' := (RestrictScalars.addEquiv ℝ ℂ _).symm.map_add
      map_smul' := fun _ _ ↦ rfl }
  exact r.trans (realificationDerivationLieEquiv (E := E) (G := G)).toLinearEquiv

@[simp]
theorem realificationDerivationEquiv_apply (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    realificationDerivationEquiv (E := E) (G := G) X =
      realificationDerivationLieEquiv (E := E) (G := G)
        ((RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm X) := by
  rfl

/-- `realificationDerivationEquiv` preserves the Lie bracket. -/
theorem realificationDerivationEquiv_lie (X Y : GroupLieAlgebra 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
    let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
    realificationDerivationEquiv (E := E) (G := G) ⁅X, Y⁆ =
      ⁅realificationDerivationEquiv (E := E) (G := G) X,
        realificationDerivationEquiv (E := E) (G := G) Y⁆ := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  dsimp only
  rw [realificationDerivationEquiv_apply, realificationDerivationEquiv_apply,
    realificationDerivationEquiv_apply]
  have hsymm : (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm ⁅X, Y⁆ =
      ⁅(RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm X,
        (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm Y⁆ := rfl
  rw [hsymm, LieEquiv.map_lie]

/-- The exponential map of a finite-dimensional complex Lie group. -/
def complexLieExp (X : GroupLieAlgebra 𝓘(ℂ, E) G) : G := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  exact lieExp (I := 𝓘(ℝ, E)) (realificationDerivationEquiv (E := E) (G := G) X)

/-- Definitional unfolding of `LieGroup.complexLieExp`. -/
theorem complexLieExp_def (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
    let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    complexLieExp (E := E) (G := G) X =
      lieExp (I := 𝓘(ℝ, E)) (realificationDerivationEquiv (E := E) (G := G) X) := by
  rfl

@[simp]
theorem complexLieExp_zero : complexLieExp (E := E) (G := G) 0 = 1 := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  rw [complexLieExp_def, map_zero, lieExp_zero]

/-- Commuting elements of the complex Lie algebra exponentiate multiplicatively. -/
theorem complexLieExp_add_of_lie_eq_zero {X Y : GroupLieAlgebra 𝓘(ℂ, E) G}
    (hXY : let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top; ⁅X, Y⁆ = 0) :
    complexLieExp (E := E) (G := G) (X + Y) =
      complexLieExp (E := E) (G := G) X * complexLieExp (E := E) (G := G) Y := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  have hcommR : ⁅realificationDerivationEquiv (E := E) (G := G) X,
      realificationDerivationEquiv (E := E) (G := G) Y⁆ = 0 := by
    rw [← realificationDerivationEquiv_lie, hXY, map_zero]
  rw [complexLieExp_def, complexLieExp_def, complexLieExp_def, map_add]
  exact lieExp_add_of_lie_eq_zero (I := 𝓘(ℝ, E)) hcommR

@[simp]
theorem complexLieExp_add_smul (X : GroupLieAlgebra 𝓘(ℂ, E) G) (z w : ℂ) :
    complexLieExp (E := E) (G := G) ((z + w) • X) =
      complexLieExp (E := E) (G := G) (z • X) * complexLieExp (E := E) (G := G) (w • X) := by
  rw [add_smul]
  refine complexLieExp_add_of_lie_eq_zero ?_
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  rw [lie_smul, smul_lie, lie_self, smul_zero, smul_zero]

@[simp]
theorem complexLieExp_neg (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    complexLieExp (E := E) (G := G) (-X) = (complexLieExp (E := E) (G := G) X)⁻¹ := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  rw [complexLieExp_def, complexLieExp_def, map_neg, lieExp_neg]

/-- Conjugation intertwines `complexLieExp` with the complex adjoint action. -/
theorem complexLieExp_conj (g : G) (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    g * complexLieExp (E := E) (G := G) X * g⁻¹ =
      complexLieExp (E := E) (G := G) (adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g X) := by
  let _ : LieGroup 𝓘(ℝ, E) ω G := lieGroup_real_omega (E := E) (G := G)
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le le_top
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  rw [complexLieExp_def, complexLieExp_def, conj_lieExp (I := 𝓘(ℝ, E)) g]
  congr 1
  let h1 := ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G)
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G) h1
  refine e.injective ?_
  have had := restrictScalarsLieEquiv_tangentAd ℝ (E := E) (G := G) g X
  rw [← tangentAd_apply (I := 𝓘(ℂ, E)) g X, realificationDerivationEquiv_apply,
    realificationDerivationEquiv_apply, realificationDerivationLieEquiv_apply,
    realificationDerivationLieEquiv_apply]
  have he1 (Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
      e (tangentToLeftInvariantDerivation Z) = Z := by
    rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply h1, LieEquiv.apply_symm_apply]
  change e (Ad (I := 𝓘(ℝ, E)) g (tangentToLeftInvariantDerivation
      ((TauCeti.Lie.restrictScalarsLieEquiv ℝ (A := ℂ) (E := E) (G := G))
        ((RestrictScalars.addEquiv ℝ ℂ _).symm X)))) =
    e (tangentToLeftInvariantDerivation
      ((TauCeti.Lie.restrictScalarsLieEquiv ℝ (A := ℂ) (E := E) (G := G))
        ((RestrictScalars.addEquiv ℝ ℂ _).symm (tangentAd (I := 𝓘(ℂ, E)) g X))))
  rw [leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, he1, he1]
  exact had.symm

/-- `complexLieExp` is real smooth (`C^∞`). -/
theorem contMDiff_complexLieExp_real :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun X : E ↦ complexLieExp (E := E) (G := G) X) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let L0 : E →ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G :=
    (realificationDerivationEquiv (E := E) (G := G)).toLinearMap
  let L : E →L[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G := L0.toContinuousLinearMap
  have heq : (fun X : E ↦ complexLieExp (E := E) (G := G) X) =
      lieExp (I := 𝓘(ℝ, E)) (G := G) ∘ L := by
    ext X
    exact complexLieExp_def (E := E) (G := G) X
  rw [heq]
  exact (contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := G)).comp L.contDiff.contMDiff

/-- `complexLieExp` is holomorphic everywhere. -/
theorem mdifferentiable_complexLieExp :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun X : E ↦ complexLieExp (E := E) (G := G) X) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation 𝓘(ℝ, E) G) := FiniteDimensional.completeSpace ℝ _
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  intro X₀
  have hreal : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun X : E ↦ complexLieExp (E := E) (G := G) X) X₀ :=
    (contMDiff_complexLieExp_real (E := E) (G := G) X₀).mdifferentiableAt (by simp)
  refine mdifferentiableAt_of_real_map_I hreal fun v ↦ ?_
  let L0 : E →ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G :=
    (realificationDerivationEquiv (E := E) (G := G)).toLinearMap
  let L : E →L[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G := L0.toContinuousLinearMap
  have hcomp_eq : (fun X : E ↦ complexLieExp (E := E) (G := G) X) =
      lieExp (I := 𝓘(ℝ, E)) (G := G) ∘ L := by
    ext X
    exact complexLieExp_def (E := E) (G := G) X
  have hLdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) L X₀ :=
    (L.contDiff (n := ω)).contMDiff.mdifferentiableAt (by simp)
  have hexpdiff : MDifferentiableAt 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) 𝓘(ℝ, E)
      (lieExp (I := 𝓘(ℝ, E)) (G := G)) (L X₀) :=
    ((contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := G)).mdifferentiable (by simp)) (L X₀)
  have hmf : ∀ w : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun X : E ↦ complexLieExp (E := E) (G := G) X) X₀ w : E) =
        (mulInvariantVectorField (I := 𝓘(ℝ, E))
          (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
            BoundarylessManifold.isInteriorPoint
            (oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
              (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (L X₀))) (L w)))
          (complexLieExp (E := E) (G := G) (X₀ : GroupLieAlgebra 𝓘(ℂ, E) G)) : E) := by
    intro w
    have hcongr : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun X : E ↦ complexLieExp (E := E) (G := G) X) X₀ w :
        E) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (lieExp (I := 𝓘(ℝ, E)) (G := G) ∘ L) X₀ w : E) :=
      congrArg (fun u ↦ (u : E)) (DFunLike.congr_fun
        (mfderiv_congr (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := X₀) hcomp_eq) w)
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (lieExp (I := 𝓘(ℝ, E)) (G := G) ∘ L) X₀ w : E) =
        (mfderiv 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) 𝓘(ℝ, E)
          (lieExp (I := 𝓘(ℝ, E)) (G := G)) (L X₀)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) L X₀ w) : E) :=
      congrArg (fun u ↦ (u : E)) (mfderiv_comp_apply (I := 𝓘(ℝ, E))
        (I' := 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G)) (I'' := 𝓘(ℝ, E)) X₀ hexpdiff hLdiff w)
    have hLw : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) L X₀ w :
        LeftInvariantDerivation 𝓘(ℝ, E) G) = L w := by
      rw [mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
      rfl
    have heval := LeftInvariantDerivation.mfderiv_lieExp_apply (I := 𝓘(ℝ, E)) (G := G) (L X₀) (L w)
    dsimp only at heval
    have h2 : (mfderiv 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) 𝓘(ℝ, E)
        (lieExp (I := 𝓘(ℝ, E)) (G := G)) (L X₀) (L w) : E) =
        (mulInvariantVectorField (I := 𝓘(ℝ, E))
          (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
            BoundarylessManifold.isInteriorPoint
            (oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
              (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (L X₀))) (L w)))
          (complexLieExp (E := E) (G := G) (X₀ : GroupLieAlgebra 𝓘(ℂ, E) G)) : E) := by
      have hL_eq : L X₀ = realificationDerivationEquiv (E := E) (G := G) X₀ := rfl
      have hexp_eq : lieExp (I := 𝓘(ℝ, E)) (G := G) (L X₀) =
          complexLieExp (E := E) (G := G) (X₀ : GroupLieAlgebra 𝓘(ℂ, E) G) :=
        hL_eq.symm ▸ (complexLieExp_def (E := E) (G := G) X₀).symm
      exact (congrArg (fun u ↦ (u : E)) heval).trans (by rw [hexp_eq])
    exact hcongr.trans (hcomp.trans ((congrArg (fun z ↦ (mfderiv
      𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) 𝓘(ℝ, E)
      (lieExp (I := 𝓘(ℝ, E)) (G := G)) (L X₀) z : E)) hLw).trans h2))
  change ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun X : E ↦ complexLieExp (E := E) (G := G) X) X₀ :
      E →L[ℝ] E) (Complex.I • v) : E) =
    Complex.I • (show E from
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun X : E ↦ complexLieExp (E := E) (G := G) X) X₀ :
        E →L[ℝ] E) v)
  rw [hmf (Complex.I • v), hmf v]
  let L_inv0 : LeftInvariantDerivation 𝓘(ℝ, E) G →ₗ[ℝ] E :=
    (realificationDerivationEquiv (E := E) (G := G)).symm.toLinearMap
  let L_inv : LeftInvariantDerivation 𝓘(ℝ, E) G →L[ℝ] E := L_inv0.toContinuousLinearMap
  let J_D : LeftInvariantDerivation 𝓘(ℝ, E) G →L[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G :=
    L.comp ((Complex.I • ContinuousLinearMap.id ℝ E).comp L_inv)
  have hL_inv_L : ∀ w : E, L_inv (L w) = w := fun w ↦
    (realificationDerivationEquiv (E := E) (G := G)).symm_apply_apply w
  have hLI : ∀ w : E, L (Complex.I • w) = J_D (L w) := fun w ↦ by
    simp [J_D, hL_inv_L w]
  have hcomm_ad : (LinearMap.toContinuousLinearMap
      (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (L X₀))) * J_D =
      J_D * (LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (L X₀))) := by
    apply ContinuousLinearMap.ext
    intro Z
    obtain ⟨w, rfl⟩ := (realificationDerivationEquiv (E := E) (G := G)).surjective Z
    let wE : E := w
    let x₀' : GroupLieAlgebra 𝓘(ℂ, E) G := X₀
    change ⁅L X₀, J_D (L wE)⁆ = J_D ⁅L X₀, L wE⁆
    have hL_eq : ∀ z : GroupLieAlgebra 𝓘(ℂ, E) G, L (z : E) =
        realificationDerivationEquiv (E := E) (G := G) z := fun _ ↦ rfl
    have hLI_w : Complex.I • wE = ((Complex.I • w : GroupLieAlgebra 𝓘(ℂ, E) G) : E) := rfl
    have hbr : ⁅L X₀, J_D (L wE)⁆ =
        L ((⁅x₀', Complex.I • w⁆ : GroupLieAlgebra 𝓘(ℂ, E) G) : E) := by
      rw [← hLI wE, hLI_w, hL_eq (Complex.I • w), hL_eq x₀']
      exact (realificationDerivationEquiv_lie (E := E) (G := G) x₀' (Complex.I • w)).symm
    have hbr' : ((⁅x₀', Complex.I • w⁆ : GroupLieAlgebra 𝓘(ℂ, E) G) : E) =
        Complex.I • ((⁅x₀', w⁆ : GroupLieAlgebra 𝓘(ℂ, E) G) : E) :=
      congrArg (fun z : GroupLieAlgebra 𝓘(ℂ, E) G ↦ (z : E)) (lie_smul Complex.I x₀' w)
    have hbr2 : J_D ⁅L X₀, L wE⁆ =
        L (Complex.I • ((⁅x₀', w⁆ : GroupLieAlgebra 𝓘(ℂ, E) G) : E)) := by
      have h2 := (realificationDerivationEquiv_lie (E := E) (G := G) x₀' w).symm
      change ⁅L X₀, L wE⁆ = L ((⁅x₀', w⁆ : GroupLieAlgebra 𝓘(ℂ, E) G) : E) at h2
      have h3 := hLI ((⁅x₀', w⁆ : GroupLieAlgebra 𝓘(ℂ, E) G) : E)
      exact (congrArg J_D h2).trans h3.symm
    exact hbr.trans ((congrArg L hbr').trans hbr2.symm)
  have hseries := congrArg (fun T : _ →L[ℝ] _ ↦ T (L v))
    (oneSubExpNegDivSelf_comp_clm _ J_D hcomm_ad)
  change (oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
      (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (L X₀)))) (J_D (L v)) =
    J_D (oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
      (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (L X₀))) (L v)) at hseries
  rw [hLI v, hseries]
  let W := oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
    (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (L X₀))) (L v)
  obtain ⟨u, hu⟩ := (realificationDerivationEquiv (E := E) (G := G)).surjective W
  let _ : LieGroup 𝓘(ℝ, E) ω G := lieGroup_real_omega (E := E) (G := G)
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le le_top
  have hrt (z : GroupLieAlgebra 𝓘(ℂ, E) G) :
      (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
        BoundarylessManifold.isInteriorPoint
        (realificationDerivationEquiv (E := E) (G := G) z) : E) = (z : E) := by
    have he := leftInvariantDerivationLieEquivGroupLieAlgebra_apply (I := 𝓘(ℝ, E)) (G := G)
      BoundarylessManifold.isInteriorPoint (realificationDerivationEquiv (E := E) (G := G) z)
    rw [← he, realificationDerivationEquiv_apply, realificationDerivationLieEquiv_apply,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply
        BoundarylessManifold.isInteriorPoint, LieEquiv.apply_symm_apply,
      restrictScalarsLieEquiv_apply, TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
      AddEquiv.apply_symm_apply]
    rfl
  let z0 : E := (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
    BoundarylessManifold.isInteriorPoint W : E)
  have heval :
      (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
        BoundarylessManifold.isInteriorPoint (J_D W) : GroupLieAlgebra 𝓘(ℝ, E) G) =
      ((Complex.I • z0 : E) : GroupLieAlgebra 𝓘(ℝ, E) G) := by
    have hz0 : z0 = (u : E) := by
      have hrt1 := hrt u
      change ((leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
        BoundarylessManifold.isInteriorPoint W : GroupLieAlgebra 𝓘(ℝ, E) G) : E) = (u : E)
      rw [← hu]
      exact hrt1
    have hJd : J_D W = realificationDerivationEquiv (E := E) (G := G) (Complex.I • u) := by
      have hL_eq : L (u : E) = realificationDerivationEquiv (E := E) (G := G) u := rfl
      have hli := hLI (u : E)
      have hI_eq : L (Complex.I • (u : E)) =
          realificationDerivationEquiv (E := E) (G := G) (Complex.I • u) := rfl
      rw [← hu, ← hL_eq]
      exact hli.symm.trans hI_eq
    rw [hJd, hrt (Complex.I • u), hz0]
    rfl
  let g := complexLieExp (E := E) (G := G) (X₀ : GroupLieAlgebra 𝓘(ℂ, E) G)
  have hlg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ g * x) 1 :=
    (contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ω) (a := g)).mdifferentiable (by simp) 1
  have hlg_eq : ∀ w : E,
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G ↦ g * x) 1 w : TangentSpace 𝓘(ℝ, E) (g * 1)) : E) =
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ g * x) 1 w : TangentSpace 𝓘(ℂ, E) (g * 1)) : E) := by
    intro w
    have hw := hlg.mfderiv_restrictScalarsSelf_apply ℝ
      ((RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E) (1 : G))).symm (w : E))
    simp only [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
      AddEquiv.apply_symm_apply] at hw
    exact hw.symm
  have hlin : ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ g * x) 1
      ((Complex.I • z0 : E) : TangentSpace 𝓘(ℂ, E) (1 : G)) : TangentSpace 𝓘(ℂ, E) (g * 1)) : E) =
      Complex.I • (show E from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ g * x) 1
        ((z0 : E) : TangentSpace 𝓘(ℂ, E) (1 : G))) :=
    congrArg (fun u : TangentSpace 𝓘(ℂ, E) (g * 1) ↦ (u : E))
      (ContinuousLinearMap.map_smul (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ g * x) 1) Complex.I
        (z0 : TangentSpace 𝓘(ℂ, E) (1 : G)))
  have hLHS : ((mulInvariantVectorField (I := 𝓘(ℝ, E))
      (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
        BoundarylessManifold.isInteriorPoint (J_D W)) g : TangentSpace 𝓘(ℝ, E) g) : E) =
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ g * x) 1
        ((Complex.I • z0 : E) : TangentSpace 𝓘(ℂ, E) (1 : G)) :
          TangentSpace 𝓘(ℂ, E) (g * 1)) : E) := by
    have hmul := congrArg (fun ξ : GroupLieAlgebra 𝓘(ℝ, E) G ↦
      (show E from mulInvariantVectorField (I := 𝓘(ℝ, E)) ξ g)) heval
    exact hmul.trans (hlg_eq (Complex.I • z0))
  have hRHS : Complex.I • (show E from mulInvariantVectorField (I := 𝓘(ℝ, E))
      (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
        BoundarylessManifold.isInteriorPoint W) g) =
      Complex.I • (show E from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ g * x) 1
        ((z0 : E) : TangentSpace 𝓘(ℂ, E) (1 : G))) :=
    congrArg (fun u : E ↦ Complex.I • u) (hlg_eq z0)
  exact hLHS.trans (hlin.trans hRHS.symm)

/-- `complexLieExp` is a complex-analytic local biholomorphism at the origin. -/
theorem isLocalDiffeomorphAt_complexLieExp_zero :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (fun X : E ↦ complexLieExp (E := E) (G := G) X) 0 := by
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty (E := E) (G := G)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let L0 : E →ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G :=
    (realificationDerivationEquiv (E := E) (G := G)).toLinearMap
  let L : E →L[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G := L0.toContinuousLinearMap
  have hcomp_eq : (fun X : E ↦ complexLieExp (E := E) (G := G) X) =
      lieExp (I := 𝓘(ℝ, E)) (G := G) ∘ L := by
    ext X
    exact complexLieExp_def (E := E) (G := G) X
  have hreal_diff0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun X : E ↦ complexLieExp (E := E) (G := G) X) 0 = ContinuousLinearMap.id ℝ E := by
    have hLdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) L 0 :=
      (L.contDiff (n := ω)).contMDiff.mdifferentiableAt (by simp)
    have hexpdiff : MDifferentiableAt 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) 𝓘(ℝ, E)
        (lieExp (I := 𝓘(ℝ, E)) (G := G)) (L 0) :=
      ((contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := G)).mdifferentiable (by simp)) (L 0)
    apply ContinuousLinearMap.ext
    intro v
    have hcongr := DFunLike.congr_fun
      (mfderiv_congr (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := (0 : E)) hcomp_eq) v
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, E))
      (I' := 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G)) (I'' := 𝓘(ℝ, E)) 0 hexpdiff hLdiff v
    have hLw : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) L 0 v :
        LeftInvariantDerivation 𝓘(ℝ, E) G) = L v := by
      rw [mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
      rfl
    have heval := LeftInvariantDerivation.mfderiv_lieExp_apply (I := 𝓘(ℝ, E)) (G := G) (L 0) (L v)
    dsimp only at heval
    have hL0 : L (0 : E) = 0 := map_zero L
    have had0 : LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) 0 = 0 := by
      ext X
      simp
    rw [hL0, had0, map_zero, oneSubExpNegDivSelf_zero,
      _root_.one_apply_eq_self, lieExp_zero, mulInvariantVectorField_one] at heval
    let _ : LieGroup 𝓘(ℝ, E) ω G := lieGroup_real_omega (E := E) (G := G)
    let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le le_top
    have he : (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
        BoundarylessManifold.isInteriorPoint (L v) : E) = v := by
      let vC : GroupLieAlgebra 𝓘(ℂ, E) G := (v : E)
      have he' := leftInvariantDerivationLieEquivGroupLieAlgebra_apply (I := 𝓘(ℝ, E)) (G := G)
        BoundarylessManifold.isInteriorPoint (realificationDerivationEquiv (E := E) (G := G) vC)
      change (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
          BoundarylessManifold.isInteriorPoint
          (realificationDerivationEquiv (E := E) (G := G) vC) : E) = (vC : E)
      rw [← he', realificationDerivationEquiv_apply, realificationDerivationLieEquiv_apply,
        ← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply
          BoundarylessManifold.isInteriorPoint, LieEquiv.apply_symm_apply,
        restrictScalarsLieEquiv_apply, TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
        AddEquiv.apply_symm_apply]
      rfl
    have heval' : mfderiv 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) 𝓘(ℝ, E)
        (lieExp (I := 𝓘(ℝ, E)) (G := G)) (L 0) (L v) =
        (v : TangentSpace 𝓘(ℝ, E) (1 : G)) := by
      have h1 : (mfderiv 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, E) G) 𝓘(ℝ, E)
          (lieExp (I := 𝓘(ℝ, E)) (G := G)) 0 (L v) : E) = v :=
        (congrArg (fun u ↦ (u : E)) heval).trans he
      rw [hL0]
      exact h1
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun X : E ↦ complexLieExp (E := E) (G := G) X) 0 v : E) =
        (v : E) := by
      have hh := hcongr.trans (hcomp.trans (congrArg (mfderiv _ _ _ (L 0)) hLw))
      exact (congrArg (fun u ↦ (u : E)) hh).trans (congrArg (fun u ↦ (u : E)) heval')
    exact h3.trans (ContinuousLinearMap.id_apply v).symm
  have hcdiff : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (fun X : E ↦ complexLieExp (E := E) (G := G) X) :=
    (mdifferentiable_complexLieExp (E := E) (G := G)).contMDiff (n := ω)
  have hmfC : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E)
      (fun X : E ↦ complexLieExp (E := E) (G := G) X) 0 : E →L[ℂ] E) =
      (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) := by
    apply ContinuousLinearMap.ext
    intro v
    have hdiff := mdifferentiable_complexLieExp (E := E) (G := G) 0
    have hv := hdiff.mfderiv_restrictScalarsSelf_apply ℝ
      ((RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E) (0 : E))).symm v)
    simp only [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
      AddEquiv.apply_symm_apply] at hv
    have hv' : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E)
        (fun X : E ↦ complexLieExp (E := E) (G := G) X) 0 v : E) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
          (fun X : E ↦ complexLieExp (E := E) (G := G) X) 0 v : E) := hv
    rw [hreal_diff0] at hv'
    exact hv'
  let _ : BoundarylessManifold 𝓘(ℂ, E) E := inferInstance
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hcdiff.contMDiffOn isOpen_univ (Set.mem_univ 0)
    BoundarylessManifold.isInteriorPoint (by simp)
    (e := (ContinuousLinearEquiv.refl ℂ E :
      TangentSpace 𝓘(ℂ, E) (0 : E) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, E) (complexLieExp (E := E) (G := G) 0)))
    hmfC.symm

omit [FiniteDimensional ℂ E] in
/-- The complex adjoint operator `g ↦ Ad_g` on `E →L[ℂ] E` is holomorphic. -/
theorem mdifferentiable_adjointContinuousLinearMap_complex :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E →L[ℂ] E)
      (fun g : G ↦ show E →L[ℂ] E from adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g) := by
  intro g
  let e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) (1 : G)
  let A : TangentSpace 𝓘(ℂ, E) (1 : G) →L[ℂ] E := e.continuousLinearMapAt ℂ 1
  let B : E →L[ℂ] TangentSpace 𝓘(ℂ, E) (1 : G) := e.symmL ℂ 1
  let Amodel : E →L[ℂ] E := A
  let Bmodel : E →L[ℂ] E := B
  let f : G → G → G := fun x y ↦ x * y * x⁻¹
  let c : G → G := fun _ ↦ 1
  have hf : CMDiffAt ω (Function.uncurry f) (g, c g) := by
    have heq : Function.uncurry f = fun p : G × G ↦ p.1 * p.2 * p.1⁻¹ := rfl
    rw [heq]
    exact ((contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv).contMDiffAt
  have h := hf.mfderiv (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) (J := 𝓘(ℂ, E))
    (m := ω) (n := ω) f c contMDiffAt_const (by simp)
  have hfc : (fun x ↦ f x (c x)) = c := by funext x; simp [f, c]
  rw [hfc] at h
  have h' : CMDiffAt ω (fun x : G ↦ Bmodel.comp
      ((ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℂ, E)) E (TangentSpace 𝓘(ℂ, E))
        (1 : G) (1 : G) (1 : G) (1 : G) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (f x) 1)).comp Amodel)) g :=
    (contMDiffAt_const (c := Bmodel)).clm_comp (h.clm_comp (contMDiffAt_const (c := Amodel)))
  refine (h'.mdifferentiableAt (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro x
  have hadj : (adjointContinuousLinearMap (I := 𝓘(ℂ, E)) x : E →L[ℂ] E) =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (f x) 1 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [adjointContinuousLinearMap_apply]
    congr 1
    apply mfderiv_congr
    funext y
    exact conjDiffeomorph_apply x y
  have hcancel (ϕ : E →L[ℂ] E) : Bmodel.comp
      ((ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℂ, E)) E (TangentSpace 𝓘(ℂ, E))
        (1 : G) (1 : G) (1 : G) (1 : G) ϕ).comp Amodel) = ϕ := by
    apply ContinuousLinearMap.ext
    intro v
    have htriv (w : TangentSpace 𝓘(ℂ, E) (1 : G)) :
        e.symmL ℂ 1 (e.continuousLinearMapAt ℂ 1 w) = w :=
      Bundle.Trivialization.symmL_continuousLinearMapAt e
        (FiberBundle.mem_baseSet_trivializationAt' 1) w
    simp only [ContinuousLinearMap.inCoordinates, Bmodel, Amodel, B, A, e]
    have hv1 : e.symmL ℂ 1 (e.continuousLinearMapAt ℂ 1 (v : E)) = (v : E) := htriv v
    have hv2 : e.symmL ℂ 1 (e.continuousLinearMapAt ℂ 1 ((ϕ v : E))) = (ϕ v : E) := htriv (ϕ v)
    change B (A (ϕ (B (A v)))) = ϕ v
    exact congrArg (fun z : E ↦ B (A (ϕ z))) hv1 |>.trans hv2
  exact hadj.trans (hcancel (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (f x) 1)).symm

omit [FiniteDimensional ℂ E] in
/-- The complex adjoint representation `G →* (E →L[ℂ] E)ˣ`. -/
def adjointRepComplex : G →* (E →L[ℂ] E)ˣ where
  toFun g :=
    { val := adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g
      inv := adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g⁻¹
      val_inv := by
        ext v
        have h := DFunLike.congr_fun (adjointContinuousLinearMap_mul (I := 𝓘(ℂ, E)) g g⁻¹) v
        rw [mul_inv_cancel, adjointContinuousLinearMap_one] at h
        exact h.symm
      inv_val := by
        ext v
        have h := DFunLike.congr_fun (adjointContinuousLinearMap_mul (I := 𝓘(ℂ, E)) g⁻¹ g) v
        rw [inv_mul_cancel, adjointContinuousLinearMap_one] at h
        exact h.symm }
  map_one' := Units.ext (by
    ext v
    exact DFunLike.congr_fun (adjointContinuousLinearMap_one (I := 𝓘(ℂ, E))) v)
  map_mul' g h := Units.ext (by
    ext v
    exact DFunLike.congr_fun (adjointContinuousLinearMap_mul (I := 𝓘(ℂ, E)) g h) v)

omit [FiniteDimensional ℂ E] in
@[simp]
theorem coe_adjointRepComplex_apply (g : G) :
    ((adjointRepComplex (E := E) (G := G) g : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) =
      adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g := by
  rfl

/-- The complex adjoint representation of a finite-dimensional complex Lie group is holomorphic. -/
theorem mdifferentiable_adjointRepComplex :
    let _ : CompleteSpace (E →L[ℂ] E) := FiniteDimensional.completeSpace ℂ _
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E →L[ℂ] E) (adjointRepComplex (E := E) (G := G)) := by
  let _ : CompleteSpace (E →L[ℂ] E) := FiniteDimensional.completeSpace ℂ _
  dsimp only
  have hval : (Units.val ∘ (adjointRepComplex (E := E) (G := G) : G → (E →L[ℂ] E)ˣ)) =
      fun g : G ↦ (adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g : E →L[ℂ] E) := rfl
  have hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E →L[ℂ] E)
      (Units.val ∘ (adjointRepComplex (E := E) (G := G) : G → (E →L[ℂ] E)ˣ)) :=
    hval ▸ mdifferentiable_adjointContinuousLinearMap_complex (E := E) (G := G)
  exact (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    (hd.contMDiff (n := ω))).mdifferentiable (by simp)

end ComplexExp

end LieGroup
