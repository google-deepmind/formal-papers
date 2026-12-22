/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Faithfulness
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import TauCeti.Geometry.Lie.Adjoint.Representation.Differential
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Sard.EqualDimension

/-!
# Smooth Automorphism Actions, Crossed Homomorphisms, and Relative Rota–Baxter Operators

This module develops smooth group actions by Lie group automorphisms, smooth crossed
homomorphisms on Lie groups, their infinitesimal Lie-algebraic counterparts, and relative
Rota–Baxter inversion.

## Main declarations

- `LieCohomology.IsSmoothAutHom`, `LieCohomology.SmoothAutHom`: smooth group actions
  `Θ : G →* MulAut H`, including `trivial`, `conj`, `comp`, the induced Lie algebra automorphisms
  `SmoothAutHom.tilde`, the smooth linear representation `SmoothAutHom.toContRepresentation`, and
  the infinitesimal derivation homomorphism `SmoothAutHom.toLieDerivationHom`.
- `LieCohomology.IsSmoothCrossedHom`, `LieCohomology.SmoothCrossedHom`: smooth crossed homomorphisms
  `D : G → H` with respect to `Θ` (`D (a * b) = D a * Θ a (D b)`), including group-law identities,
  `SmoothCrossedHom.ofHom`, and `SmoothCrossedHom.inv` for the conjugation action.
- `LieCohomology.IsRelRotaBaxter`, `LieCohomology.SmoothCrossedHom.ofRelRotaBaxterDiffeomorph`,
  `LieCohomology.SmoothCrossedHom.ofBijectiveRelRotaBaxter`: inversion of smooth relative
  Rota–Baxter operators both in the diffeomorphism case and for bijective smooth maps between
  equal-dimensional manifolds with Lindelöf domain via Sard's theorem and translation invariance.
- `LieCohomology.IsLieCrossedHom`, `LieCohomology.LieCrossedHom`: Lie algebra crossed homomorphisms
  `d : L₁ →ₗ[R] L₂` with respect to `θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂`, the twisted derivation
  representation `LieCrossedHom.ad`, and the twisted module carrier `LieCrossedHom.TwistedModule`.

## References

* Jun Jiang, *Deformations of crossed homomorphisms on Lie groups*, arXiv:2512.12973 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace LieCohomology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Smooth group actions by Lie group automorphisms -/

section SmoothAutHomDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] (J : ModelWithCorners ℝ E' M')
  (H : Type*) [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- Predicate expressing that a group homomorphism `Θ : G →* MulAut H` defines a jointly smooth
evaluation action `(a, h) ↦ Θ a h` on `G × H`. -/
@[expose] def IsSmoothAutHom (Θ : G →* MulAut H) : Prop :=
  ContMDiff (I.prod J) J ∞ (fun p : G × H ↦ Θ p.1 p.2)

@[simp, grind =]
theorem isSmoothAutHom_iff (Θ : G →* MulAut H) :
    IsSmoothAutHom I G J H Θ ↔ ContMDiff (I.prod J) J ∞ (fun p : G × H ↦ Θ p.1 p.2) :=
  Iff.rfl

/-- Smooth group action `Θ : G →* MulAut H` by Lie group automorphisms of `H`. -/
structure SmoothAutHom where
  /-- The underlying monoid homomorphism `G →* MulAut H`. -/
  toMonoidHom : G →* MulAut H
  /-- Joint smoothness of `(a, h) ↦ toMonoidHom a h`. -/
  contMDiff_toFun : ContMDiff (I.prod J) J ∞ (fun p : G × H ↦ toMonoidHom p.1 p.2)

/-- Predicate-bundle correspondence for `SmoothAutHom`. -/
theorem isSmoothAutHom_toMonoidHom (Θ : SmoothAutHom I G J H) :
    IsSmoothAutHom I G J H Θ.toMonoidHom :=
  Θ.contMDiff_toFun

end SmoothAutHomDef

namespace SmoothAutHom

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

instance : FunLike (SmoothAutHom I G J H) G (MulAut H) where
  coe Θ := Θ.toMonoidHom
  coe_injective Θ₁ Θ₂ h := by
    cases Θ₁
    cases Θ₂
    congr 1
    exact DFunLike.coe_injective h

instance : MonoidHomClass (SmoothAutHom I G J H) G (MulAut H) where
  map_mul Θ := Θ.toMonoidHom.map_mul
  map_one Θ := Θ.toMonoidHom.map_one

@[simp, grind =]
theorem coe_mk (Θ : G →* MulAut H)
    (hΘ : ContMDiff (I.prod J) J ∞ (fun p : G × H ↦ Θ p.1 p.2)) :
    ⇑(⟨Θ, hΘ⟩ : SmoothAutHom I G J H) = Θ :=
  rfl

@[simp, grind =]
theorem toMonoidHom_apply (Θ : SmoothAutHom I G J H) (a : G) :
    Θ.toMonoidHom a = Θ a :=
  rfl

/-- Extensionality for `SmoothAutHom`: equal evaluation maps yield equal smooth actions. -/
@[ext]
theorem ext {Θ₁ Θ₂ : SmoothAutHom I G J H} (h : ∀ a : G, Θ₁ a = Θ₂ a) : Θ₁ = Θ₂ :=
  DFunLike.ext Θ₁ Θ₂ h

/-- Joint smoothness of `(a, h) ↦ Θ a h`. -/
theorem contMDiff_eval (Θ : SmoothAutHom I G J H) :
    ContMDiff (I.prod J) J ∞ (fun p : G × H ↦ Θ p.1 p.2) :=
  Θ.contMDiff_toFun

/-- For every `a : G`, the automorphism `Θ a : H → H` is smooth. -/
theorem contMDiff_apply (Θ : SmoothAutHom I G J H) (a : G) :
    ContMDiff J J ∞ (Θ a) :=
  Θ.contMDiff_eval.comp (contMDiff_const.prodMk contMDiff_id)

/-- For every `a : G`, the inverse automorphism `(Θ a)⁻¹ : H → H` is smooth. -/
theorem contMDiff_symm_apply (Θ : SmoothAutHom I G J H) (a : G) :
    ContMDiff J J ∞ (Θ a).symm := by
  have h : ⇑(Θ a).symm = ⇑(Θ a⁻¹) := by
    funext x
    change (Θ a)⁻¹ x = Θ a⁻¹ x
    rw [map_inv]
  rw [h]
  exact Θ.contMDiff_apply a⁻¹

/-- The automorphism `Θ a` packaged as a smooth monoid morphism `H → H`. -/
@[expose] def toContMDiffMonoidMorphism (Θ : SmoothAutHom I G J H) (a : G) :
    ContMDiffMonoidMorphism J J ∞ H H where
  toMonoidHom := (Θ a).toMonoidHom
  contMDiff_toFun := Θ.contMDiff_apply a

@[simp, grind =]
theorem coe_toContMDiffMonoidMorphism (Θ : SmoothAutHom I G J H) (a : G) :
    ⇑(Θ.toContMDiffMonoidMorphism a) = Θ a :=
  rfl

@[simp]
theorem toContMDiffMonoidMorphism_one (Θ : SmoothAutHom I G J H) :
    Θ.toContMDiffMonoidMorphism 1 = ContMDiffMonoidMorphism.id := by
  apply DFunLike.coe_injective
  funext h
  simp

@[simp]
theorem toContMDiffMonoidMorphism_mul (Θ : SmoothAutHom I G J H) (a b : G) :
    Θ.toContMDiffMonoidMorphism (a * b) =
      (Θ.toContMDiffMonoidMorphism a).comp (Θ.toContMDiffMonoidMorphism b) := by
  apply DFunLike.coe_injective
  funext h
  simp [MulAut.mul_apply]

/-- For a Lie group `G`, joint smoothness of the inverse action `(a, h) ↦ (Θ a)⁻¹ h`. -/
theorem contMDiff_symm_eval [LieGroup I ∞ G] (Θ : SmoothAutHom I G J H) :
    ContMDiff (I.prod J) J ∞ (fun p : G × H ↦ (Θ p.1).symm p.2) := by
  have heq : (fun p : G × H ↦ (Θ p.1).symm p.2) = fun p : G × H ↦ Θ p.1⁻¹ p.2 := by
    funext p
    have hinv : Θ p.1⁻¹ = (Θ p.1).symm := by
      rw [map_inv]
      rfl
    exact congrArg (fun φ : MulAut H ↦ φ p.2) hinv.symm
  rw [heq]
  exact Θ.contMDiff_eval.comp (((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd)

/-- The trivial smooth automorphism action of `G` on `H`. -/
@[expose] def trivial : SmoothAutHom I G J H :=
  ⟨1, by simpa only [MonoidHom.one_apply, MulAut.one_apply] using contMDiff_snd⟩

@[simp, grind =]
theorem trivial_apply (a : G) : trivial (I := I) (G := G) (J := J) (H := H) a = 1 :=
  rfl

/-- Pullback of a smooth automorphism action along a smooth group homomorphism. -/
@[expose] def comp {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ : Type*} [TopologicalSpace M₀] {I₀ : ModelWithCorners ℝ E₀ M₀}
    {G₀ : Type*} [TopologicalSpace G₀] [ChartedSpace M₀ G₀] [Group G₀]
    (Θ : SmoothAutHom I G J H) (φ : ContMDiffMonoidMorphism I₀ I ∞ G₀ G) :
    SmoothAutHom I₀ G₀ J H :=
  ⟨Θ.toMonoidHom.comp φ.toMonoidHom,
    Θ.contMDiff_eval.comp ((φ.contMDiff_toFun.comp contMDiff_fst).prodMk contMDiff_snd)⟩

@[simp, grind =]
theorem comp_apply {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ : Type*} [TopologicalSpace M₀] {I₀ : ModelWithCorners ℝ E₀ M₀}
    {G₀ : Type*} [TopologicalSpace G₀] [ChartedSpace M₀ G₀] [Group G₀]
    (Θ : SmoothAutHom I G J H) (φ : ContMDiffMonoidMorphism I₀ I ∞ G₀ G) (a : G₀) :
    Θ.comp φ a = Θ (φ a) :=
  rfl

/-- Conjugation as a smooth automorphism action of a Lie group `G` on itself. -/
@[expose] def conj [LieGroup I ∞ G] : SmoothAutHom I G I G :=
  ⟨{ toFun := MulAut.conj
     map_one' := MulEquiv.ext fun _ ↦ by simp
     map_mul' := fun a b ↦ MulEquiv.ext fun x ↦ by simp [mul_assoc] },
    (contMDiff_conj_prod (I := I) (n := ∞))⟩

@[simp, grind =]
theorem conj_apply [LieGroup I ∞ G] (a x : G) : conj (I := I) (G := G) a x = a * x * a⁻¹ :=
  MulAut.conj_apply a x

end Basic

section LieAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- The induced Lie algebra automorphism
$\widetilde{\Theta}(a) \colon \mathfrak{h} \xrightarrow{\sim} \mathfrak{h}$
obtained by differentiating $\Theta(a)$ at the identity of `H`. -/
@[expose] def tilde [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (Θ : SmoothAutHom I G J H) (a : G) :
    LeftInvariantDerivation J H ≃ₗ⁅ℝ⁆ LeftInvariantDerivation J H :=
  { toLieHom := lieMap (Θ.toContMDiffMonoidMorphism a)
    invFun := lieMap (Θ.toContMDiffMonoidMorphism a⁻¹)
    left_inv := fun X ↦ by
      calc
        lieMap (Θ.toContMDiffMonoidMorphism a⁻¹) (lieMap (Θ.toContMDiffMonoidMorphism a) X)
            = ((lieMap (Θ.toContMDiffMonoidMorphism a⁻¹)).comp
                (lieMap (Θ.toContMDiffMonoidMorphism a))) X := rfl
        _ = lieMap ((Θ.toContMDiffMonoidMorphism a⁻¹).comp (Θ.toContMDiffMonoidMorphism a)) X := by
              rw [lieMap_comp]
        _ = lieMap ContMDiffMonoidMorphism.id X := by
              rw [← toContMDiffMonoidMorphism_mul, inv_mul_cancel, toContMDiffMonoidMorphism_one]
        _ = X := by rw [lieMap_id]; rfl
    right_inv := fun X ↦ by
      calc
        lieMap (Θ.toContMDiffMonoidMorphism a) (lieMap (Θ.toContMDiffMonoidMorphism a⁻¹) X)
            = ((lieMap (Θ.toContMDiffMonoidMorphism a)).comp
                (lieMap (Θ.toContMDiffMonoidMorphism a⁻¹))) X := rfl
        _ = lieMap ((Θ.toContMDiffMonoidMorphism a).comp (Θ.toContMDiffMonoidMorphism a⁻¹)) X := by
              rw [lieMap_comp]
        _ = lieMap ContMDiffMonoidMorphism.id X := by
              rw [← toContMDiffMonoidMorphism_mul, mul_inv_cancel, toContMDiffMonoidMorphism_one]
        _ = X := by rw [lieMap_id]; rfl }

@[simp]
theorem tilde_toLieHom [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (Θ : SmoothAutHom I G J H) (a : G) :
    (Θ.tilde a).toLieHom = lieMap (Θ.toContMDiffMonoidMorphism a) :=
  rfl

@[simp]
theorem tilde_apply [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (Θ : SmoothAutHom I G J H) (a : G) (u : LeftInvariantDerivation J H) :
    Θ.tilde a u = lieMap (Θ.toContMDiffMonoidMorphism a) u :=
  rfl

@[simp]
theorem tilde_symm_apply [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (Θ : SmoothAutHom I G J H) (a : G) (u : LeftInvariantDerivation J H) :
    (Θ.tilde a).symm u = lieMap (Θ.toContMDiffMonoidMorphism a⁻¹) u :=
  rfl

@[simp]
theorem tilde_one [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (Θ : SmoothAutHom I G J H) :
    Θ.tilde 1 = LieEquiv.refl :=
  LieEquiv.ext fun u ↦ by simp [tilde_apply]

@[simp]
theorem tilde_mul [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (Θ : SmoothAutHom I G J H) (a b : G) :
    Θ.tilde (a * b) = (Θ.tilde b).trans (Θ.tilde a) :=
  LieEquiv.ext fun u ↦ by simp [tilde_apply, lieMap_comp]

private def derivModelEquiv' [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H] :
    LeftInvariantDerivation J H ≃L[ℝ] E' :=
  leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toContinuousLinearEquiv

private def modelEnd (Θ : SmoothAutHom I G J H) [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    [T2Space H] (a : G) : E' →L[ℝ] E' :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  (derivModelEquiv' (J := J) (H := H)).conjContinuousAlgEquiv
    (LinearMap.toContinuousLinearMap (Θ.tilde a).toLinearMap)

private lemma modelEnd_eq_mfderiv [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (a : G) :
    modelEnd Θ a = mfderiv J J (Θ a) (1 : H) := by
  apply ContinuousLinearMap.ext
  intro v
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' := derivModelEquiv' (J := J) (H := H)
  let u := e.symm v
  have hv : v = e u := (e.apply_symm_apply v).symm
  rw [hv]
  have h1 : modelEnd Θ a (e u) = e (Θ.tilde a u) := by
    change e ((Θ.tilde a) (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  have h2 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
    (Θ.toContMDiffMonoidMorphism a) u
  dsimp only at h2
  rw [tilde_apply] at h1
  rw [coe_toContMDiffMonoidMorphism] at h2
  rw [h1]
  exact h2

omit [Group H] in
private lemma cancel_inCoordinates_at' {x : H}
    [IsManifold J 1 H] (ϕ : TangentSpace J x →L[ℝ] TangentSpace J x) :
    let e := trivializationAt E' (TangentSpace J) x
    (e.symmL ℝ x).comp
      ((ContinuousLinearMap.inCoordinates E' (TangentSpace J) E' (TangentSpace J)
        x x x x ϕ).comp (e.continuousLinearMapAt ℝ x)) = ϕ := by
  apply ContinuousLinearMap.ext
  intro v
  have hcancel (w : TangentSpace J x) :
      (trivializationAt E' (TangentSpace J) x).symmL ℝ x
        ((trivializationAt E' (TangentSpace J) x).continuousLinearMapAt ℝ x w) = w := by
    rw [Bundle.Trivialization.symmL_continuousLinearMapAt]
    exact FiberBundle.mem_baseSet_trivializationAt' x
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [hcancel, hcancel]

private theorem contMDiff_modelEnd [FiniteDimensional ℝ E'] [IsManifold I ∞ G] [LieGroup J ∞ H]
    [T2Space H] (Θ : SmoothAutHom I G J H) :
    ContMDiff I 𝓘(ℝ, E' →L[ℝ] E') ∞ (modelEnd Θ) := by
  intro a
  let e := trivializationAt E' (TangentSpace J) (1 : H)
  let A : E' →L[ℝ] TangentSpace J (1 : H) := e.symmL ℝ 1
  let B : TangentSpace J (1 : H) →L[ℝ] E' := e.continuousLinearMapAt ℝ 1
  let Amodel : E' →L[ℝ] E' := A
  let Bmodel : E' →L[ℝ] E' := B
  let f : G → H → H := fun x h ↦ Θ x h
  let c : G → H := fun _ ↦ 1
  have hf : CMDiffAt ∞ (Function.uncurry f) (a, c a) := Θ.contMDiff_eval (a, c a)
  have h := hf.mfderiv (m := ∞) f c contMDiffAt_const (by simp)
  have hfc : (fun x ↦ f x (c x)) = c := by
    funext x
    simp [f, c]
  rw [hfc] at h
  have hA : CMDiffAt ∞ (fun _ : G ↦ Amodel) a := contMDiffAt_const
  have hB : CMDiffAt ∞ (fun _ : G ↦ Bmodel) a := contMDiffAt_const
  have h' := hA.clm_comp (h.clm_comp hB)
  convert h' using 1
  funext x
  rw [modelEnd_eq_mfderiv Θ x]
  symm
  exact cancel_inCoordinates_at' (J := J) (x := (1 : H)) (mfderiv J J (Θ x) 1)

/-- Smooth induced linear representation $\widetilde{\Theta} \colon G \to \mathrm{GL}(\mathfrak{h})$
of a smooth automorphism action `Θ` on the Lie algebra `LeftInvariantDerivation J H`. -/
@[expose] def toContRepresentation [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) :
    ContRepresentation ℝ G (LeftInvariantDerivation J H) :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  .ofMonoidHom
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap (Θ.tilde a).toLinearMap
      map_one' := by
        apply ContinuousLinearMap.ext
        intro u
        simp
      map_mul' := fun a b ↦ by
        apply ContinuousLinearMap.ext
        intro u
        simp }

theorem toContRepresentation_apply [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (a : G) (u : LeftInvariantDerivation J H) :
    Θ.toContRepresentation a u = Θ.tilde a u :=
  rfl

/-- The operator-valued representation `Θ.toContRepresentation` is smooth. -/
theorem contMDiff_toContRepresentation [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (Θ : SmoothAutHom I G J H) :
    ContMDiff I 𝓘(ℝ, LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H) ∞
      Θ.toContRepresentation := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' := derivModelEquiv' (J := J) (H := H)
  have hfun : ⇑Θ.toContRepresentation =
      fun a : G ↦ e.symm.conjContinuousAlgEquiv (modelEnd Θ a) := by
    funext a
    apply ContinuousLinearMap.ext
    intro u
    change Θ.toContRepresentation a u = e.symm (modelEnd Θ a (e u))
    have hm : modelEnd Θ a (e u) = e (Θ.tilde a u) := by
      change e ((Θ.tilde a) (e.symm (e u))) = _
      rw [e.symm_apply_apply]
    rw [hm, e.symm_apply_apply, toContRepresentation_apply]
  rw [hfun]
  exact e.symm.conjContinuousAlgEquiv.toContinuousLinearEquiv.contDiff.contMDiff.comp
    (contMDiff_modelEnd Θ)

/-- Evaluation of `Θ.toContRepresentation` is jointly smooth on `G × 𝔥`. -/
theorem contMDiff_toContRepresentation_eval [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (Θ : SmoothAutHom I G J H) :
    ContMDiff (I.prod 𝓘(ℝ, LeftInvariantDerivation J H)) 𝓘(ℝ, LeftInvariantDerivation J H) ∞
      (fun p : G × LeftInvariantDerivation J H ↦ Θ.toContRepresentation p.1 p.2) :=
  ((Θ.contMDiff_toContRepresentation).comp contMDiff_fst).clm_apply contMDiff_snd

/-- For the conjugation action, `SmoothAutHom.conj.toContRepresentation` coincides with the group
adjoint representation `TauCeti.Lie.Ad`. -/
@[simp]
theorem toContRepresentation_conj_apply [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
    (a : G) (X : LeftInvariantDerivation I G) :
    (conj (I := I) (G := G)).toContRepresentation a X = Ad (I := I) a X := by
  apply (leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint).injective
  have h1 := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap
    ((conj (I := I) (G := G)).toContMDiffMonoidMorphism a) X
  have h2 := leftInvariantDerivationLieEquivGroupLieAlgebra_Ad (I := I) a X
  have hconj : ⇑((conj (I := I) (G := G)).toContMDiffMonoidMorphism a) =
      ⇑(conjDiffeomorph (I := I) (n := 1) a) := by
    funext x
    rw [coe_toContMDiffMonoidMorphism, conj_apply (I := I),
      conjDiffeomorph_apply (I := I) (n := 1) a x]
  rw [toContRepresentation_apply, tilde_apply]
  simp only [LieEquiv.coe_toLieHom]
  rw [h1, hconj, h2, tangentAd_apply, adjointContinuousLinearMap_apply]

private lemma modelEnd_one [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) :
    modelEnd Θ 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' := derivModelEquiv' (J := J) (H := H)
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  calc
    modelEnd Θ 1 v = e (Θ.tilde 1 (e.symm v)) := rfl
    _ = e (e.symm v) := by rw [tilde_one, LieEquiv.refl_apply]
    _ = (1 : E' →L[ℝ] E') v := by rw [← hv]; rfl

private lemma modelEnd_mul [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (a b : G) :
    modelEnd Θ (a * b) = modelEnd Θ a * modelEnd Θ b := by
  apply ContinuousLinearMap.ext
  intro v
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' := derivModelEquiv' (J := J) (H := H)
  calc
    modelEnd Θ (a * b) v = e (Θ.tilde (a * b) (e.symm v)) := rfl
    _ = e (Θ.tilde a (Θ.tilde b (e.symm v))) := by rw [tilde_mul, LieEquiv.trans_apply]
    _ = e (Θ.tilde a (e.symm (e (Θ.tilde b (e.symm v))))) := by rw [e.symm_apply_apply]
    _ = (modelEnd Θ a * modelEnd Θ b) v := rfl

private def modelUnitHom [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) :
    let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    ContMDiffMonoidMorphism I 𝓘(ℝ, E' →L[ℝ] E') ∞ G (E' →L[ℝ] E')ˣ :=
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  { toFun := fun a ↦
      { val := modelEnd Θ a
        inv := modelEnd Θ a⁻¹
        val_inv := by rw [← modelEnd_mul, mul_inv_cancel, modelEnd_one]
        inv_val := by rw [← modelEnd_mul, inv_mul_cancel, modelEnd_one] }
    map_one' := by
      apply Units.ext
      exact modelEnd_one Θ
    map_mul' := fun a b ↦ by
      apply Units.ext
      exact modelEnd_mul Θ a b
    contMDiff_toFun := by
      apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      exact contMDiff_modelEnd Θ }

private def conjBracketCLM [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H] :
    E' →L[ℝ] (E' →L[ℝ] E') :=
  let e := derivModelEquiv' (J := J) (H := H)
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ e ⁅e.symm x, e.symm y⁆
          map_add' := fun y₁ y₂ ↦ by simp [lie_add]
          map_smul' := fun r y ↦ by simp [lie_smul] }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp [add_lie]
      map_smul' := fun r x ↦ by
        ext y
        simp [smul_lie] }

private lemma conjBracketCLM_apply [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (u v : LeftInvariantDerivation J H) :
    let e := derivModelEquiv' (J := J) (H := H)
    conjBracketCLM (J := J) (H := H) (e u) (e v) = e ⁅u, v⁆ := by
  let e := derivModelEquiv' (J := J) (H := H)
  change e ⁅e.symm (e u), e.symm (e v)⁆ = e ⁅u, v⁆
  rw [e.symm_apply_apply, e.symm_apply_apply]

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma hasDerivAt_modelUnitHom [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [T2Space G] [T2Space H]
    (Θ : SmoothAutHom I G J H) (X : LeftInvariantDerivation I G) :
    let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
    HasDerivAt
      (fun t : ℝ ↦ modelEnd Θ (lieExp (I := I) (t • X)))
      (unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X)) 0 := by
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let R := E' →L[ℝ] E'
  let θ₀ : R := unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X)
  have hθ : θ₀ = unitsLieAlgebraEquiv (lieMap (modelUnitHom Θ) X) :=
    unitsLieAlgebraLieEquiv_apply _
  have hγ_eq : ∀ t : ℝ,
      modelEnd Θ (lieExp (I := I) (t • X)) =
        (TauCeti.expUnitHom θ₀ (Multiplicative.ofAdd t) : R) := by
    intro t
    have h1 : modelUnitHom Θ (lieExp (I := I) (t • X)) =
        lieExp (I := 𝓘(ℝ, R)) (t • lieMap (modelUnitHom Θ) X) := by
      have hm := map_lieExp (modelUnitHom Θ) (t • X)
      rw [map_smul] at hm
      exact hm
    have h2 : lieExp (I := 𝓘(ℝ, R)) (t • lieMap (modelUnitHom Θ) X) =
        TauCeti.expUnitHom θ₀ (Multiplicative.ofAdd t) := by
      have hm := DFunLike.congr_fun
        (oneParameterSubgroup_eq_expUnitHom (R := R) (lieMap (modelUnitHom Θ) X))
        (Multiplicative.ofAdd t)
      rw [oneParameterSubgroup_apply, ← hθ] at hm
      exact hm
    exact congrArg Units.val (h1.trans h2)
  exact (TauCeti.hasDerivAt_expUnitHom_val_zero θ₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hγ_eq)

private def modelDerivOp [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (X : LeftInvariantDerivation I G) :
    LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let e := derivModelEquiv' (J := J) (H := H)
  e.symm.conjContinuousAlgEquiv (unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X))

private lemma modelDerivOp_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (X : LeftInvariantDerivation I G)
    (u : LeftInvariantDerivation J H) :
    let e := derivModelEquiv' (J := J) (H := H)
    e (modelDerivOp Θ X u) =
      unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X) (e u) := by
  let e := derivModelEquiv' (J := J) (H := H)
  change e (e.symm (unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X) (e u))) = _
  exact e.apply_symm_apply _

private lemma tilde_deriv_leibniz [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [T2Space G] [T2Space H]
    (Θ : SmoothAutHom I G J H) (X : LeftInvariantDerivation I G)
    (u v : LeftInvariantDerivation J H) :
    modelDerivOp Θ X ⁅u, v⁆ = ⁅modelDerivOp Θ X u, v⁆ + ⁅u, modelDerivOp Θ X v⁆ := by
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let e := derivModelEquiv' (J := J) (H := H)
  let θ₀ := unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X)
  have hderiv : HasDerivAt (fun t : ℝ ↦ modelEnd Θ (lieExp (I := I) (t • X))) θ₀ 0 :=
    hasDerivAt_modelUnitHom Θ X
  have hderiv_apply (w : LeftInvariantDerivation J H) :
      HasDerivAt (fun t : ℝ ↦ modelEnd Θ (lieExp (I := I) (t • X)) (e w))
        (e (modelDerivOp Θ X w)) 0 := by
    rw [modelDerivOp_apply]
    exact (ContinuousLinearMap.apply ℝ E' (e w)).hasFDerivAt.comp_hasDerivAt 0 hderiv
  let br := conjBracketCLM (J := J) (H := H)
  have hprod : HasDerivAt
      (fun t : ℝ ↦ modelEnd Θ (lieExp (I := I) (t • X)) (e ⁅u, v⁆))
      (e ⁅modelDerivOp Θ X u, v⁆ + e ⁅u, modelDerivOp Θ X v⁆) 0 := by
    have hfun : (fun t : ℝ ↦ modelEnd Θ (lieExp (I := I) (t • X)) (e ⁅u, v⁆)) =
        fun t : ℝ ↦ br (modelEnd Θ (lieExp (I := I) (t • X)) (e u))
          (modelEnd Θ (lieExp (I := I) (t • X)) (e v)) := by
      funext t
      have hm (w : LeftInvariantDerivation J H) :
          modelEnd Θ (lieExp (I := I) (t • X)) (e w) = e (Θ.tilde (lieExp (I := I) (t • X)) w) := by
        change e (Θ.tilde (lieExp (I := I) (t • X)) (e.symm (e w))) = _
        rw [e.symm_apply_apply]
      rw [hm u, hm v, hm ⁅u, v⁆, LieEquiv.map_lie, conjBracketCLM_apply]
    rw [hfun]
    have hstep := (br.hasFDerivAt.comp_hasDerivAt 0 (hderiv_apply u)).clm_apply (hderiv_apply v)
    simp only [Function.comp_apply, zero_smul, lieExp_zero, modelEnd_one,
      one_apply_eq_self] at hstep
    exact hstep.congr_deriv <| by
      rw [conjBracketCLM_apply, conjBracketCLM_apply]
  apply e.injective
  rw [map_add]
  exact (hderiv_apply ⁅u, v⁆).unique hprod

/-- The infinitesimal Lie algebra action $\theta \colon \mathfrak{g} \to \mathrm{Der}(\mathfrak{h})$
associated to a smooth automorphism action `Θ : SmoothAutHom I G J H`. -/
def toLieDerivationHom [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] (Θ : SmoothAutHom I G J H) :
    LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieDerivation ℝ (LeftInvariantDerivation J H) (LeftInvariantDerivation J H) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let e := derivModelEquiv' (J := J) (H := H)
  let φ := unitsLieAlgebraLieEquiv.toLieHom.comp (lieMap (modelUnitHom Θ))
  { toFun := fun X ↦
      { toLinearMap := (modelDerivOp Θ X).toLinearMap
        leibniz' := fun u v ↦ by
          change modelDerivOp Θ X ⁅u, v⁆ = ⁅u, modelDerivOp Θ X v⁆ - ⁅v, modelDerivOp Θ X u⁆
          rw [← lie_skew v, sub_neg_eq_add, add_comm]
          exact tilde_deriv_leibniz Θ X u v }
    map_add' := fun X Y ↦ by
      apply LieDerivation.ext
      intro u
      change e.symm.conjContinuousAlgEquiv (φ (X + Y)) u =
        e.symm.conjContinuousAlgEquiv (φ X) u + e.symm.conjContinuousAlgEquiv (φ Y) u
      rw [map_add, map_add, add_apply]
    map_smul' := fun r X ↦ by
      apply LieDerivation.ext
      intro u
      change e.symm.conjContinuousAlgEquiv (φ (r • X)) u =
        r • e.symm.conjContinuousAlgEquiv (φ X) u
      rw [map_smul, map_smul, smul_apply]
    map_lie' := fun {X Y} ↦ by
      apply LieDerivation.ext
      intro u
      rw [LieDerivation.commutator_apply, LieDerivation.mk_coe, LieDerivation.mk_coe]
      change e.symm.conjContinuousAlgEquiv (φ ⁅X, Y⁆) u =
        e.symm.conjContinuousAlgEquiv (φ X) (e.symm.conjContinuousAlgEquiv (φ Y) u) -
          e.symm.conjContinuousAlgEquiv (φ Y) (e.symm.conjContinuousAlgEquiv (φ X) u)
      rw [φ.map_lie, LieRing.of_associative_ring_bracket, map_sub, _root_.map_mul, _root_.map_mul,
        sub_apply]
      rfl }

/-- Computing `Θ.toLieDerivationHom` via the manifold differential of `Θ.toContRepresentation`
at `1`. -/
theorem toLieDerivationHom_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (X : LeftInvariantDerivation I G)
    (u : LeftInvariantDerivation J H) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Θ.toLieDerivationHom X u =
      (show LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H from
        mfderiv I 𝓘(ℝ, LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H)
          Θ.toContRepresentation 1
          (pointDerivationEquivTangentSpace (I := I) 1
            BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) u := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let e := derivModelEquiv' (J := J) (H := H)
  let R := LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H
  let v : GroupLieAlgebra I G :=
    leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X
  have hv : v = pointDerivationEquivTangentSpace (I := I) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X) :=
    leftInvariantDerivationEquivGroupLieAlgebra_apply (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X
  have hmf : HasMFDerivAt I 𝓘(ℝ, E' →L[ℝ] E') (modelEnd Θ) 1
      (mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (modelEnd Θ) 1) :=
    ((contMDiff_modelEnd Θ).mdifferentiable (by simp) 1).hasMFDerivAt
  have hd_rhs := hmf.hasDerivAt_comp_mulInvariantExp_smul_zero v
  have hfun : (fun t : ℝ ↦ modelEnd Θ (mulInvariantExp (I := I) (G := G) (t • v))) =
      fun t : ℝ ↦ modelEnd Θ (lieExp (I := I) (t • X)) := by
    funext t
    rw [lieExp_eq_mulInvariantExp, map_smul]
  rw [hfun] at hd_rhs
  have hclm : unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X) =
      mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (modelEnd Θ) 1 v :=
    (hasDerivAt_modelUnitHom Θ X).unique hd_rhs
  have hrep_eq : ⇑Θ.toContRepresentation =
      e.symm.conjContinuousAlgEquiv.toContinuousLinearEquiv ∘ modelEnd Θ := by
    funext a
    apply ContinuousLinearMap.ext
    intro w
    change Θ.toContRepresentation a w = e.symm (modelEnd Θ a (e w))
    have hm : modelEnd Θ a (e w) = e (Θ.tilde a w) := by
      change e (Θ.tilde a (e.symm (e w))) = _
      rw [e.symm_apply_apply]
    rw [hm, e.symm_apply_apply, toContRepresentation_apply]
  let conjE := e.symm.conjContinuousAlgEquiv.toContinuousLinearEquiv
  let conjL : (E' →L[ℝ] E') →L[ℝ] R := conjE
  have hcomp : (show R from mfderiv I 𝓘(ℝ, R) Θ.toContRepresentation 1 v) =
      conjE (mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (modelEnd Θ) 1 v) := by
    have hcomp' := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, E' →L[ℝ] E')) (I'' := 𝓘(ℝ, R))
      (1 : G) conjE.mdifferentiableAt ((contMDiff_modelEnd Θ).mdifferentiable (by simp) 1) v
    have hmf : mfderiv 𝓘(ℝ, E' →L[ℝ] E') 𝓘(ℝ, R) conjE (modelEnd Θ 1) = conjL :=
      conjL.hasMFDerivAt.mfderiv
    rw [hmf] at hcomp'
    rw [hrep_eq]
    exact hcomp'
  have hlhs : Θ.toLieDerivationHom X u =
      conjE (unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X)) u :=
    rfl
  have hop : conjE (unitsLieAlgebraLieEquiv (lieMap (modelUnitHom Θ) X)) =
      (show R from mfderiv I 𝓘(ℝ, R) Θ.toContRepresentation 1
        (pointDerivationEquivTangentSpace (I := I) 1
          BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) := by
    rw [hclm, ← hcomp]
    exact congrArg (fun z ↦ show R from mfderiv I 𝓘(ℝ, R) Θ.toContRepresentation 1 z) hv
  rw [hlhs]
  exact congrArg (fun T : R ↦ T u) hop

/-- Evaluating `Θ.toLieDerivationHom X u` via the differential of `g ↦ Θ.toContRepresentation g u`
at the identity. -/
theorem toLieDerivationHom_apply_eval [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (X : LeftInvariantDerivation I G)
    (u : LeftInvariantDerivation J H) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Θ.toLieDerivationHom X u =
      (show LeftInvariantDerivation J H from
        mfderiv I 𝓘(ℝ, LeftInvariantDerivation J H) (fun g : G ↦ Θ.toContRepresentation g u) 1
          (pointDerivationEquivTangentSpace (I := I) 1
            BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hclm := Θ.toLieDerivationHom_apply X u
  let evalU := (ContinuousLinearMap.apply ℝ (LeftInvariantDerivation J H)) u
  have hcomp := mfderiv_comp_apply (I := I)
    (I' := 𝓘(ℝ, LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H))
    (I'' := 𝓘(ℝ, LeftInvariantDerivation J H)) (1 : G)
    evalU.mdifferentiableAt (Θ.contMDiff_toContRepresentation.mdifferentiable (by simp) 1)
    (pointDerivationEquivTangentSpace (I := I) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))
  rw [evalU.hasMFDerivAt.mfderiv] at hcomp
  exact hclm.trans hcomp.symm

/-- The infinitesimal derivation action associated to conjugation is the Lie algebra adjoint action
`⁅X, Y⁆`. -/
@[simp]
theorem toLieDerivationHom_conj [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (X Y : LeftInvariantDerivation I G) :
    (conj (I := I) (G := G)).toLieDerivationHom X Y = ⁅X, Y⁆ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [toLieDerivationHom_apply_eval]
  have hfun : (fun g : G ↦ (conj (I := I) (G := G)).toContRepresentation g Y) =
      fun g : G ↦ Ad (I := I) g Y := by
    funext g
    exact toContRepresentation_conj_apply g Y
  rw [hfun]
  have hmf := mfderiv_Ad_apply_one (I := I) (G := G) X Y
  dsimp only at hmf
  rw [LieAlgebra.ad_apply] at hmf
  exact hmf

end LieAction

end SmoothAutHom

/-! ### 2. Smooth crossed homomorphisms on Lie groups -/

section SmoothCrossedHomDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- Predicate expressing that `D : G → H` is a smooth crossed homomorphism (smooth `1`-cocycle)
with respect to `Θ : SmoothAutHom I G J H`: `D` is `C^∞` and `D (a * b) = D a * Θ a (D b)`. -/
@[expose] def IsSmoothCrossedHom (Θ : SmoothAutHom I G J H) (D : G → H) : Prop :=
  ContMDiff I J ∞ D ∧ ∀ a b : G, D (a * b) = D a * Θ a (D b)

@[simp, grind =]
theorem isSmoothCrossedHom_iff (Θ : SmoothAutHom I G J H) (D : G → H) :
    IsSmoothCrossedHom Θ D ↔ ContMDiff I J ∞ D ∧ ∀ a b : G, D (a * b) = D a * Θ a (D b) :=
  Iff.rfl

/-- Smooth crossed homomorphism `D : G → H` with respect to a smooth automorphism action `Θ`. -/
structure SmoothCrossedHom (Θ : SmoothAutHom I G J H) where
  /-- The underlying map `G → H`. -/
  toFun : G → H
  /-- Smoothness of the underlying map `D : G → H`. -/
  contMDiff_toFun : ContMDiff I J ∞ toFun
  /-- The defining cocycle identity `D (a * b) = D a * Θ a (D b)`. -/
  map_mul' : ∀ a b : G, toFun (a * b) = toFun a * Θ a (toFun b)

/-- Predicate-bundle correspondence for `SmoothCrossedHom`. -/
theorem isSmoothCrossedHom_toFun {Θ : SmoothAutHom I G J H} (D : SmoothCrossedHom Θ) :
    IsSmoothCrossedHom Θ D.toFun :=
  ⟨D.contMDiff_toFun, D.map_mul'⟩

end SmoothCrossedHomDef

namespace SmoothCrossedHom

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]
  {Θ : SmoothAutHom I G J H}

instance : FunLike (SmoothCrossedHom Θ) G H where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by
    cases D₁
    cases D₂
    congr 1

@[simp, grind =]
theorem coe_mk (D : G → H) (hsm : ContMDiff I J ∞ D)
    (hmul : ∀ a b : G, D (a * b) = D a * Θ a (D b)) :
    ⇑(⟨D, hsm, hmul⟩ : SmoothCrossedHom Θ) = D :=
  rfl

@[simp, grind =]
theorem toFun_apply (D : SmoothCrossedHom Θ) (a : G) :
    D.toFun a = D a :=
  rfl

/-- Extensionality for `SmoothCrossedHom`: equal underlying maps give equal cocycles. -/
@[ext]
theorem ext {D₁ D₂ : SmoothCrossedHom Θ} (h : ∀ a : G, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

/-- Smoothness of a crossed homomorphism. -/
theorem contMDiff (D : SmoothCrossedHom Θ) : ContMDiff I J ∞ D :=
  D.contMDiff_toFun

/-- The defining cocycle identity `D (a * b) = D a * Θ a (D b)`. -/
theorem map_mul (D : SmoothCrossedHom Θ) (a b : G) : D (a * b) = D a * Θ a (D b) :=
  D.map_mul' a b

@[simp]
theorem map_one (D : SmoothCrossedHom Θ) : D 1 = 1 := by
  have h := D.map_mul 1 1
  rw [mul_one, _root_.map_one Θ, MulAut.one_apply] at h
  exact left_eq_mul.mp h

@[simp]
theorem map_inv (D : SmoothCrossedHom Θ) (a : G) : D a⁻¹ = (Θ a⁻¹ (D a))⁻¹ := by
  have h := D.map_mul a⁻¹ a
  rw [inv_mul_cancel, D.map_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The trivial crossed homomorphism sending every element of `G` to `1 : H`. -/
@[expose] def trivial : SmoothCrossedHom Θ :=
  ⟨fun _ ↦ 1, contMDiff_const, fun _ _ ↦ by simp⟩

@[simp, grind =]
theorem trivial_apply (a : G) : (trivial (Θ := Θ)) a = 1 :=
  rfl

/-- Every smooth group homomorphism is a crossed homomorphism for the trivial action. -/
@[expose] def ofHom (φ : ContMDiffMonoidMorphism I J ∞ G H) :
    SmoothCrossedHom (SmoothAutHom.trivial (I := I) (G := G) (J := J) (H := H)) :=
  ⟨φ, φ.contMDiff_toFun, fun a b ↦ by simp⟩

@[simp, grind =]
theorem ofHom_apply (φ : ContMDiffMonoidMorphism I J ∞ G H) (a : G) :
    ofHom φ a = φ a :=
  rfl

/-- Group inversion `a ↦ a⁻¹` is a smooth crossed homomorphism for the conjugation action. -/
@[expose] def inv [LieGroup I ∞ G] :
    SmoothCrossedHom (SmoothAutHom.conj (I := I) (G := G)) :=
  ⟨fun a ↦ a⁻¹, contMDiff_inv I ∞, fun a b ↦ by
    simp only [SmoothAutHom.conj_apply]
    group⟩

@[simp, grind =]
theorem inv_apply [LieGroup I ∞ G] (a : G) : inv (I := I) (G := G) a = a⁻¹ :=
  rfl

end Basic

end SmoothCrossedHom

/-! ### 3. Relative Rota–Baxter operators and their inverses -/

section RelRotaBaxter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- A smooth map `B : H → G` is a **smooth relative Rota–Baxter operator** with respect to
`Θ : SmoothAutHom I G J H` if `B h₁ * B h₂ = B (h₁ * Θ (B h₁) h₂)` for all `h₁, h₂ : H`. -/
@[expose] def IsRelRotaBaxter
    (Θ : SmoothAutHom I G J H) (B : H → G) : Prop :=
  ContMDiff J I ∞ B ∧ ∀ h₁ h₂ : H, B h₁ * B h₂ = B (h₁ * Θ (B h₁) h₂)

@[simp, grind =]
theorem isRelRotaBaxter_iff
    (Θ : SmoothAutHom I G J H) (B : H → G) :
    IsRelRotaBaxter Θ B ↔
      ContMDiff J I ∞ B ∧ ∀ h₁ h₂ : H, B h₁ * B h₂ = B (h₁ * Θ (B h₁) h₂) :=
  Iff.rfl

namespace SmoothCrossedHom

/-- If a smooth relative Rota–Baxter operator `B : H ≃ₘ^∞⟮J, I⟯ G` is a smooth diffeomorphism,
then `B.symm` is a smooth crossed homomorphism with respect to `Θ`. -/
@[expose] def ofRelRotaBaxterDiffeomorph
    (Θ : SmoothAutHom I G J H) (B : H ≃ₘ^∞⟮J, I⟯ G)
    (hB : ∀ h₁ h₂ : H, B h₁ * B h₂ = B (h₁ * Θ (B h₁) h₂)) :
    SmoothCrossedHom Θ :=
  ⟨B.symm, B.symm.contMDiff, fun a b ↦ by
    have h := hB (B.symm a) (B.symm b)
    rw [B.apply_symm_apply a, B.apply_symm_apply b] at h
    calc
      B.symm (a * b) = B.symm (B (B.symm a * Θ a (B.symm b))) := congrArg B.symm h
      _ = B.symm a * Θ a (B.symm b) := B.symm_apply_apply _⟩

@[simp]
theorem coe_ofRelRotaBaxterDiffeomorph
    (Θ : SmoothAutHom I G J H) (B : H ≃ₘ^∞⟮J, I⟯ G)
    (hB : ∀ h₁ h₂ : H, B h₁ * B h₂ = B (h₁ * Θ (B h₁) h₂)) :
    ⇑(ofRelRotaBaxterDiffeomorph Θ B hB) = B.symm :=
  rfl

/-- **Sard automatic-smoothness inversion of bijective relative Rota–Baxter operators.**
A bijective smooth relative Rota–Baxter operator `B : H → G` between equal-dimensional
finite-dimensional Lie groups with Lindelöf domain automatically has a smooth inverse `B⁻¹`,
which is a smooth crossed homomorphism with respect to `Θ`. -/
theorem ofBijectiveRelRotaBaxter
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H] [LindelofSpace H]
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E)
    (Θ : SmoothAutHom I G J H) (B : H → G)
    (hB : IsRelRotaBaxter Θ B) (hbij : Function.Bijective B) :
    ∃ D : SmoothCrossedHom Θ, (∀ a : G, B (D a) = a) ∧ ∀ h : H, D (B h) = h := by
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let e : H ≃ G := Equiv.ofBijective B hbij
  have hBD : ∀ a : G, B (e.symm a) = a := e.apply_symm_apply
  have hDB : ∀ h : H, e.symm (B h) = h := e.symm_apply_apply
  have hmul : ∀ a b : G, e.symm (a * b) = e.symm a * Θ a (e.symm b) := by
    intro a b
    have h := hB.2 (e.symm a) (e.symm b)
    rw [hBD a, hBD b] at h
    exact (congrArg e.symm h).trans (hDB _)
  have hreg_dense : Dense {y : G | IsRegularValue J I B y} :=
    TauCeti.dense_isRegularValue (I := J) (J := I) (f := B) hdim
      (hB.1.mdifferentiable (by simp))
  obtain ⟨y₀, hy₀⟩ := hreg_dense.nonempty
  have hy₀' : IsRegularValue J I B y₀ := hy₀
  let h₀ := e.symm y₀
  have hBh₀ : B h₀ = y₀ := hBD y₀
  have hreg₀ : IsRegularPoint J I B h₀ := hy₀'.isRegularPoint hBh₀
  obtain ⟨L, hL⟩ := (TauCeti.isRegularPoint_iff_isInvertible_mfderiv (I := J) (J := I)
    (f := B) (x := h₀) hdim).mp hreg₀
  have hloc : IsLocalDiffeomorphAt J I ∞ B h₀ :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hB.1.contMDiffOn isOpen_univ (Set.mem_univ h₀)
      BoundarylessManifold.isInteriorPoint (by norm_num) hL
  have hΦ_nhds : hloc.localInverse.source ∈ 𝓝 y₀ := by
    rw [← hBh₀]
    exact hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
  have hBΦ : ∀ y ∈ hloc.localInverse.source, e.symm y = hloc.localInverse y := fun y hy ↦
    ((hDB _).symm.trans (congrArg e.symm (hloc.localInverse_right_inv hy))).symm
  have hD_at_y₀ : ContMDiffAt I J ∞ e.symm y₀ := by
    have hΦ_smooth : ContMDiffAt I J ∞ hloc.localInverse y₀ := by
      rw [← hBh₀]
      exact hloc.contMDiffAt_localInverse
    exact hΦ_smooth.congr_of_eventuallyEq (Filter.eventually_of_mem hΦ_nhds hBΦ)
  have hD_smooth : ContMDiff I J ∞ e.symm := by
    intro x
    let g := y₀ * x⁻¹
    have hformula : ∀ z : G, e.symm z =
        (Θ g).symm ((e.symm g)⁻¹ * e.symm (g * z)) := by
      intro z
      have hgz := hmul g z
      calc
        e.symm z = (Θ g).symm (Θ g (e.symm z)) := ((Θ g).symm_apply_apply _).symm
        _ = (Θ g).symm ((e.symm g)⁻¹ * (e.symm g * Θ g (e.symm z))) := by group
        _ = (Θ g).symm ((e.symm g)⁻¹ * e.symm (g * z)) := by rw [← hgz]
    rw [show e.symm = fun z ↦ (Θ g).symm ((e.symm g)⁻¹ * e.symm (g * z)) from funext hformula]
    have hshift : ContMDiffAt I I ∞ (fun z : G ↦ g * z) x := contMDiff_mul_left.contMDiffAt
    have hshift_val : g * x = y₀ := by simp [g]
    have hDshift : ContMDiffAt I J ∞ (fun z : G ↦ e.symm (g * z)) x :=
      (hshift_val ▸ hD_at_y₀).comp x hshift
    exact (Θ.contMDiff_symm_apply g).contMDiffAt.comp x
      (contMDiff_mul_left.contMDiffAt.comp x hDshift)
  exact ⟨⟨e.symm, hD_smooth, hmul⟩, hBD, hDB⟩

end SmoothCrossedHom

end RelRotaBaxter

/-! ### 4. Lie algebra crossed homomorphisms and twisted modules -/

section LieCrossedHomDef

variable {R : Type*} [CommRing R]
  {L₁ : Type*} [LieRing L₁] [LieAlgebra R L₁]
  {L₂ : Type*} [LieRing L₂] [LieAlgebra R L₂]

/-- Predicate expressing that `d : L₁ →ₗ[R] L₂` is a Lie algebra crossed homomorphism with
respect to `θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂`:
`d ⁅X, Y⁆ = θ X (d Y) - θ Y (d X) + ⁅d X, d Y⁆`. -/
@[expose] def IsLieCrossedHom (θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂) (d : L₁ →ₗ[R] L₂) : Prop :=
  ∀ X Y : L₁, d ⁅X, Y⁆ = θ X (d Y) - θ Y (d X) + ⁅d X, d Y⁆

@[simp, grind =]
theorem isLieCrossedHom_iff (θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂) (d : L₁ →ₗ[R] L₂) :
    IsLieCrossedHom θ d ↔ ∀ X Y : L₁, d ⁅X, Y⁆ = θ X (d Y) - θ Y (d X) + ⁅d X, d Y⁆ :=
  Iff.rfl

/-- Lie algebra crossed homomorphism `d : L₁ →ₗ[R] L₂` with respect to an action by
derivations `θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂`. -/
structure LieCrossedHom (θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂) where
  /-- Underlying `R`-linear map `L₁ →ₗ[R] L₂`. -/
  toLinearMap : L₁ →ₗ[R] L₂
  /-- The Lie crossed homomorphism bracket identity. -/
  map_lie' : ∀ X Y : L₁,
    toLinearMap ⁅X, Y⁆ = θ X (toLinearMap Y) - θ Y (toLinearMap X) +
      ⁅toLinearMap X, toLinearMap Y⁆

/-- Predicate-bundle correspondence for `LieCrossedHom`. -/
theorem isLieCrossedHom_toLinearMap {θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂}
    (d : LieCrossedHom θ) : IsLieCrossedHom θ d.toLinearMap :=
  d.map_lie'

end LieCrossedHomDef

namespace LieCrossedHom

section Basic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]
  {L₁ : Type*} [LieRing L₁] [LieAlgebra R L₁]
  {L₂ : Type*} [LieRing L₂] [LieAlgebra R L₂]
  {θ : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂}

instance : FunLike (LieCrossedHom θ) L₁ L₂ where
  coe d := d.toLinearMap
  coe_injective d₁ d₂ h := by
    cases d₁
    cases d₂
    congr 1
    exact DFunLike.coe_injective h

instance : LinearMapClass (LieCrossedHom θ) R L₁ L₂ where
  map_add d := d.toLinearMap.map_add
  map_smulₛₗ d := d.toLinearMap.map_smul

@[simp, grind =]
theorem coe_mk (d : L₁ →ₗ[R] L₂)
    (h : ∀ X Y : L₁, d ⁅X, Y⁆ = θ X (d Y) - θ Y (d X) + ⁅d X, d Y⁆) :
    ⇑(⟨d, h⟩ : LieCrossedHom θ) = d :=
  rfl

@[simp, grind =]
theorem toLinearMap_apply (d : LieCrossedHom θ) (X : L₁) :
    d.toLinearMap X = d X :=
  rfl

/-- Extensionality for `LieCrossedHom`. -/
@[ext]
theorem ext {d₁ d₂ : LieCrossedHom θ} (h : ∀ X : L₁, d₁ X = d₂ X) : d₁ = d₂ :=
  DFunLike.ext d₁ d₂ h

/-- The defining crossed homomorphism bracket identity. -/
theorem map_lie (d : LieCrossedHom θ) (X Y : L₁) :
    d ⁅X, Y⁆ = θ X (d Y) - θ Y (d X) + ⁅d X, d Y⁆ :=
  d.map_lie' X Y

/-- The zero crossed homomorphism `0 : L₁ → L₂`. -/
@[expose] def zero : LieCrossedHom θ :=
  ⟨0, fun _ _ ↦ by simp⟩

@[simp, grind =]
theorem zero_apply (X : L₁) : (zero (θ := θ)) X = 0 :=
  rfl

/-- Every Lie algebra homomorphism is a Lie crossed homomorphism for the zero derivation action. -/
@[expose] def ofLieHom (φ : L₁ →ₗ⁅R⁆ L₂) :
    LieCrossedHom (0 : L₁ →ₗ⁅R⁆ LieDerivation R L₂ L₂) :=
  ⟨φ.toLinearMap, fun X Y ↦ by simp⟩

@[simp, grind =]
theorem ofLieHom_apply (φ : L₁ →ₗ⁅R⁆ L₂) (X : L₁) :
    ofLieHom φ X = φ X :=
  rfl

/-- The twisted representation
$\theta_{\mathfrak{d}} \colon \mathfrak{g} \to \mathfrak{gl}(\mathfrak{h})$,
$\theta_{\mathfrak{d}}(X)(u) = \theta(X)(u) + [\mathfrak{d}(X), u]_{\mathfrak{h}}$,
making $\mathfrak{h}$ into a $\mathfrak{g}$-module. -/
@[expose] def ad (d : LieCrossedHom θ) : L₁ →ₗ⁅R⁆ Module.End R L₂ :=
  { toFun := fun X ↦ (θ X).toLinearMap + (LieAlgebra.ad R L₂ (d X) : Module.End R L₂)
    map_add' := fun X Y ↦ by
      ext u
      simp [add_add_add_comm]
    map_smul' := fun r X ↦ by
      ext u
      simp [smul_add]
    map_lie' := fun {X Y} ↦ by
      ext u
      rw [Ring.lie_def]
      simp only [LinearMap.add_apply, LieDerivation.coeFn_coe, LieAlgebra.ad_apply,
        mul_apply_eq_comp, LinearMap.sub_apply]
      have hθ : (θ ⁅X, Y⁆) u = θ X (θ Y u) - θ Y (θ X u) := by
        rw [LieHom.map_lie, LieDerivation.commutator_apply]
      have hd : ⁅d ⁅X, Y⁆, u⁆ =
          ⁅θ X (d Y), u⁆ - ⁅θ Y (d X), u⁆ + ⁅⁅d X, d Y⁆, u⁆ := by
        rw [d.map_lie, add_lie, sub_lie]
      have hleb₁ : ⁅θ X (d Y), u⁆ = θ X ⁅d Y, u⁆ - ⁅d Y, θ X u⁆ := by
        have h := (θ X).apply_lie_eq_add (d Y) u
        exact eq_sub_of_add_eq' h.symm
      have hleb₂ : ⁅θ Y (d X), u⁆ = θ Y ⁅d X, u⁆ - ⁅d X, θ Y u⁆ := by
        have h := (θ Y).apply_lie_eq_add (d X) u
        exact eq_sub_of_add_eq' h.symm
      have hjac : ⁅⁅d X, d Y⁆, u⁆ = ⁅d X, ⁅d Y, u⁆⁆ - ⁅d Y, ⁅d X, u⁆⁆ :=
        eq_sub_of_add_eq (leibniz_lie (d X) (d Y) u).symm
      rw [hθ, hd, hleb₁, hleb₂, hjac]
      simp only [map_add, lie_add]
      abel }

@[simp]
theorem ad_apply (d : LieCrossedHom θ) (X : L₁) (u : L₂) :
    d.ad X u = θ X u + ⁅d X, u⁆ :=
  rfl

/-- Type synonym carrying the `LieModule R L₁` structure twisted by a Lie crossed homomorphism
`d : LieCrossedHom θ`. -/
@[expose] def TwistedModule (_d : LieCrossedHom θ) : Type _ := L₂

instance (d : LieCrossedHom θ) : AddCommGroup (TwistedModule d) :=
  inferInstanceAs (AddCommGroup L₂)

instance (d : LieCrossedHom θ) : Module R (TwistedModule d) :=
  inferInstanceAs (Module R L₂)

instance (d : LieCrossedHom θ) [Nontrivial L₂] : Nontrivial (TwistedModule d) :=
  inferInstanceAs (Nontrivial L₂)

/-- Canonical `R`-linear equivalence identifying `TwistedModule d` with `L₂`. -/
@[expose] def twistedModuleEquiv (d : LieCrossedHom θ) : TwistedModule d ≃ₗ[R] L₂ :=
  LinearEquiv.refl R L₂

instance (d : LieCrossedHom θ) : LieRingModule L₁ (TwistedModule d) where
  bracket X u := (twistedModuleEquiv d).symm (d.ad X (twistedModuleEquiv d u))
  add_lie X Y u := by simp [map_add]
  lie_add X u v := by simp [map_add]
  leibniz_lie X Y u := by
    have hlie := d.ad.map_lie (x := X) (y := Y)
    have h := congrArg
      (fun f : Module.End R L₂ ↦ (twistedModuleEquiv d).symm (f (twistedModuleEquiv d u))) hlie
    rw [Ring.lie_def, LinearMap.sub_apply] at h
    rw [mul_apply_eq_comp, mul_apply_eq_comp, map_sub] at h
    change (twistedModuleEquiv d).symm (d.ad ⁅X, Y⁆ (twistedModuleEquiv d u)) =
      (twistedModuleEquiv d).symm (d.ad X (d.ad Y (twistedModuleEquiv d u))) -
        (twistedModuleEquiv d).symm (d.ad Y (d.ad X (twistedModuleEquiv d u))) at h
    change (twistedModuleEquiv d).symm (d.ad X (twistedModuleEquiv d
        ((twistedModuleEquiv d).symm (d.ad Y (twistedModuleEquiv d u))))) =
      (twistedModuleEquiv d).symm (d.ad ⁅X, Y⁆ (twistedModuleEquiv d u)) +
        (twistedModuleEquiv d).symm (d.ad Y (twistedModuleEquiv d
          ((twistedModuleEquiv d).symm (d.ad X (twistedModuleEquiv d u)))))
    rw [(twistedModuleEquiv d).apply_symm_apply, (twistedModuleEquiv d).apply_symm_apply]
    exact eq_add_of_sub_eq h.symm

instance (d : LieCrossedHom θ) : LieModule R L₁ (TwistedModule d) where
  smul_lie t X u := by
    change (twistedModuleEquiv d).symm (d.ad (t • X) (twistedModuleEquiv d u)) =
      t • (twistedModuleEquiv d).symm (d.ad X (twistedModuleEquiv d u))
    simp [map_smul]
  lie_smul t X u := by
    change (twistedModuleEquiv d).symm (d.ad X (t • twistedModuleEquiv d u)) =
      t • (twistedModuleEquiv d).symm (d.ad X (twistedModuleEquiv d u))
    simp [map_smul]

theorem twistedModuleEquiv_apply (d : LieCrossedHom θ) (u : TwistedModule d) :
    twistedModuleEquiv d u = u :=
  rfl

theorem twistedModuleEquiv_symm_apply (d : LieCrossedHom θ) (u : L₂) :
    (twistedModuleEquiv d).symm u = u :=
  rfl

@[simp]
theorem twistedModule_lie_apply (d : LieCrossedHom θ) (X : L₁) (u : TwistedModule d) :
    twistedModuleEquiv d ⁅X, u⁆ = θ X (twistedModuleEquiv d u) + ⁅d X, twistedModuleEquiv d u⁆ :=
  rfl

end Basic

end LieCrossedHom

end LieCohomology
