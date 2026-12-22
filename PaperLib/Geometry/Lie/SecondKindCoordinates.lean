/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exponential
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Exponential.Product.Chart
public import TauCeti.Geometry.Lie.FundamentalVectorField

import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Canonical Coordinates of the Second Kind and Right Logarithmic Derivatives

This module establishes canonical coordinates of the second kind via ordered
product-of-exponentials maps on finite-dimensional smooth real Lie groups, together with the
calculus of right logarithmic derivatives, smooth action-curve differentiation, and global
uniqueness for non-autonomous right-invariant ODEs.

## Main declarations

* `LieGroup.secondKindExp`: ordered product-of-exponentials map
  `t ↦ ∏ i, lieExp (t i • X i)` on `Fin k → ℝ`.
* `LieGroup.contMDiff_secondKindExp`, `LieGroup.hasMFDerivAt_secondKindExp_zero`,
  `LieGroup.hasMFDerivAt_secondKindExp_single_zero`: `C^∞` regularity, differential at `0`, and
  coordinate-ray derivatives of `secondKindExp`.
* `LieGroup.secondKindExpDerivMap`, `LieGroup.secondKindExpMFDerivEquiv`,
  `LieGroup.isLocalDiffeomorphAt_secondKindExp_zero`, `LieGroup.exists_localInverse_secondKindExp`:
  local diffeomorphism theorem and canonical coordinates of the second kind for any Lie algebra
  basis.
* `LieGroup.rightLogDeriv`: right logarithmic derivative `d(R_{g(t)⁻¹})_{g(t)}(g'(t))`.
* `LieGroup.mulRightInvariantVectorField_rightLogDeriv`, `LieGroup.hasMFDerivAt_of_rightLogDeriv`,
  `LieGroup.rightLogDeriv_mul`, `LieGroup.rightLogDeriv_inv`, `LieGroup.rightLogDeriv_inv_mul`,
  `LieGroup.rightLogDeriv_comp_hom`, `LieGroup.rightLogDeriv_mulInvariantExp`: algebraic,
  naturality, and exponential-line laws for right logarithmic derivatives.
* `LieGroup.hasMFDerivAt_action_curve`, `LieGroup.hasMFDerivAt_action_mul_curve`: orbit-curve
  differentiation for smooth left actions.
* `LieGroup.eq_of_rightLogDeriv_eq`: global uniqueness on `ℝ` for curves with prescribed right
  logarithmic derivative and initial value.

## References

* L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón, *Geometry preserving numerical
  methods for physical systems with finite-dimensional Lie algebras*, arXiv:2308.00820 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle Function Manifold NormedSpace Set TauCeti
open scoped ContDiff LieGroup Manifold Topology

namespace LieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Canonical Product-of-Exponentials and Coordinates of the Second Kind -/

section SecondKind

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

private def finSuccCLM (k : ℕ) : (Fin (k + 1) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  { toFun := fun t => t ∘ Fin.succ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_pi fun i => continuous_apply i.succ }

/-- The ordered product-of-exponentials map `t ↦ ∏ i, lieExp (t i • X i)` on `Fin k → ℝ`. -/
def secondKindExp {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) (t : Fin k → ℝ) : G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  (List.ofFn fun i : Fin k => lieExp (I := I) (G := G) (t i • X i)).prod

/-- Defining formula for `secondKindExp`. -/
theorem secondKindExp_def {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) (t : Fin k → ℝ) :
    secondKindExp (I := I) (G := G) X t =
      let _ : T2Space G := I.t2Space_of_lieGroup ∞
      (List.ofFn fun i : Fin k => lieExp (I := I) (G := G) (t i • X i)).prod := rfl

/-- Evaluation of `secondKindExp` as a `List.prod`. -/
theorem secondKindExp_apply {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) (t : Fin k → ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExp (I := I) (G := G) X t =
      (List.ofFn fun i : Fin k => lieExp (I := I) (G := G) (t i • X i)).prod := rfl

/-- For `k = 0`, `secondKindExp` is constantly the group identity. -/
@[simp]
theorem secondKindExp_zero_dim (X : Fin 0 → LeftInvariantDerivation I G) (t : Fin 0 → ℝ) :
    secondKindExp (I := I) (G := G) X t = 1 := by simp [secondKindExp_apply]

/-- Splitting the first exponential factor off `secondKindExp` for `k + 1`. -/
theorem secondKindExp_succ {k : ℕ} (X : Fin (k + 1) → LeftInvariantDerivation I G)
    (t : Fin (k + 1) → ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExp (I := I) (G := G) X t =
      lieExp (I := I) (G := G) (t 0 • X 0) *
        secondKindExp (I := I) (G := G) (X ∘ Fin.succ) (t ∘ Fin.succ) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  simp only [secondKindExp_apply, List.ofFn_succ, List.prod_cons, Function.comp_apply]

/-- Evaluating `secondKindExp` at `0 : Fin k → ℝ` yields the group identity. -/
@[simp]
theorem secondKindExp_zero {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) :
    secondKindExp (I := I) (G := G) X 0 = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  induction k with
  | zero => exact secondKindExp_zero_dim X 0
  | succ k ih =>
    rw [secondKindExp_succ, show ((0 : Fin (k + 1) → ℝ) 0) = 0 from rfl, zero_smul,
      lieExp_zero, one_mul]
    exact ih (X ∘ Fin.succ)

/-- Evaluating `secondKindExp` along the `i`-th coordinate ray gives the one-parameter subgroup
generated by `X i`. -/
@[simp]
theorem secondKindExp_single {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (i : Fin k) (s : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExp (I := I) (G := G) X (Pi.single i s : Fin k → ℝ) =
      lieExp (I := I) (G := G) (s • X i) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [secondKindExp_succ]
    refine Fin.cases ?_ ?_ i
    · have htail : (Pi.single (0 : Fin (k + 1)) s : Fin (k + 1) → ℝ) ∘ Fin.succ = 0 := by
        ext j; simp [Fin.succ_ne_zero]
      rw [htail, secondKindExp_zero, mul_one, Pi.single_eq_same]
    · intro j
      have h0 : (Pi.single j.succ s : Fin (k + 1) → ℝ) 0 = 0 := by
        simp [(Fin.succ_ne_zero j).symm]
      have htail : (Pi.single j.succ s : Fin (k + 1) → ℝ) ∘ Fin.succ =
          (Pi.single j s : Fin k → ℝ) := by ext m; simp [Pi.single_apply, Fin.succ_inj]
      rw [h0, zero_smul, lieExp_zero, one_mul, htail]
      exact ih (X ∘ Fin.succ) j

/-- Evaluating `secondKindExp` along `Function.update 0 i s` yields `lieExp (s • X i)`. -/
theorem secondKindExp_update_zero {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (i : Fin k) (s : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExp (I := I) (G := G) X (Function.update 0 i s) =
      lieExp (I := I) (G := G) (s • X i) := by
  rw [show Function.update (0 : Fin k → ℝ) i s = (Pi.single i s : Fin k → ℝ) from by
    ext j; simp [Function.update_apply, Pi.single_apply]]
  exact secondKindExp_single X i s

/-- The ordered product-of-exponentials map `secondKindExp X` is `C^∞` on `Fin k → ℝ`. -/
theorem contMDiff_secondKindExp {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ (secondKindExp (I := I) (G := G) X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  induction k with
  | zero =>
    rw [show secondKindExp (I := I) (G := G) X = fun _ : Fin 0 → ℝ => (1 : G) from
      funext (secondKindExp_zero_dim X)]
    exact contMDiff_const
  | succ k ih =>
    rw [show secondKindExp (I := I) (G := G) X = fun t : Fin (k + 1) → ℝ =>
        lieExp (I := I) (G := G) (t 0 • X 0) *
          secondKindExp (I := I) (G := G) (X ∘ Fin.succ) (t ∘ Fin.succ) from
      funext (secondKindExp_succ X)]
    have hcoord0 : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ)
        𝓘(ℝ, LeftInvariantDerivation I G) ∞ (fun t : Fin (k + 1) → ℝ => t 0 • X 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (k + 1)) (φ := fun _ => ℝ) 0).smulRight
        (X 0)).contDiff.contMDiff
    exact ((contMDiff_lieExp (I := I) (G := G)).comp hcoord0).mul
      ((ih (X ∘ Fin.succ)).comp (finSuccCLM k).contDiff.contMDiff)

/-- The continuous linear map sending `v : TangentSpace 𝓘(ℝ, Fin k → ℝ) 0` to the tangent
vector in `TangentSpace I (secondKindExp X 0)` corresponding to `∑ i, v i • X i`. -/
def secondKindExpDerivMap {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) :
    TangentSpace 𝓘(ℝ, Fin k → ℝ) (0 : Fin k → ℝ) →L[ℝ]
      TangentSpace I (secondKindExp (I := I) (G := G) X 0) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let L : (Fin k → ℝ) →ₗ[ℝ] LeftInvariantDerivation I G :=
    { toFun v := ∑ i : Fin k, v i • X i
      map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c v := by simp [smul_smul, Finset.smul_sum] }
  let eDer : LeftInvariantDerivation I G →L[ℝ] GroupLieAlgebra I G :=
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toContinuousLinearEquiv
  ((tangentSpaceCast I (1 : G) (secondKindExp (I := I) (G := G) X 0)).toContinuousLinearMap.comp
    (eDer.comp L.toContinuousLinearMap)).comp
      (NormedSpace.fromTangentSpace (0 : Fin k → ℝ)).toContinuousLinearMap

/-- Defining formula for `secondKindExpDerivMap`. -/
theorem secondKindExpDerivMap_def {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (v : TangentSpace 𝓘(ℝ, Fin k → ℝ) (0 : Fin k → ℝ)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExpDerivMap (I := I) (G := G) X v =
      tangentSpaceCast I (1 : G) (secondKindExp (I := I) (G := G) X 0)
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint
          (∑ i : Fin k, (NormedSpace.fromTangentSpace (0 : Fin k → ℝ) v) i • X i)) := rfl

/-- Evaluation rule for `secondKindExpDerivMap`. -/
theorem secondKindExpDerivMap_apply {k : ℕ} (X : Fin k → LeftInvariantDerivation I G)
    (v : TangentSpace 𝓘(ℝ, Fin k → ℝ) (0 : Fin k → ℝ)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExpDerivMap (I := I) (G := G) X v =
      tangentSpaceCast I (1 : G) (secondKindExp (I := I) (G := G) X 0)
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint
          (∑ i : Fin k, (NormedSpace.fromTangentSpace (0 : Fin k → ℝ) v) i • X i)) := rfl

private theorem hasMFDerivAt_lieExp_smul_zero (Y : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => lieExp (I := I) (G := G) (s • Y)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint Y)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let T := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have heq : (fun s : ℝ => lieExp (I := I) (G := G) (s • Y)) =
      fun s : ℝ => mulInvariantExp (I := I) (G := G) (s • T Y) :=
    funext fun s => by rw [lieExp_eq_mulInvariantExp, map_smul]
  have h1 := hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) (T Y)
  have h1' : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => lieExp (I := I) (G := G) (s • Y)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (T Y)) := by rw [heq]; exact h1
  convert h1' using 2

/-- At `0 : Fin k → ℝ`, the manifold differential of `secondKindExp X` sends `v` to
`∑ i, v i • X i` in `T_1 G`. -/
theorem hasMFDerivAt_secondKindExp_zero {k : ℕ} (X : Fin k → LeftInvariantDerivation I G) :
    HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) I (secondKindExp (I := I) (G := G) X) 0
      (secondKindExpDerivMap (I := I) (G := G) X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let T := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  induction k with
  | zero =>
    refine ((contMDiff_secondKindExp (I := I) (G := G) X).mdifferentiableAt
      (by simp)).hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
    have hv0 : v = 0 :=
      (NormedSpace.fromTangentSpace (0 : Fin 0 → ℝ)).injective (Subsingleton.elim _ _)
    subst hv0; simp
  | succ k ih =>
    let proj0 : (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin (k + 1)) (φ := fun _ => ℝ) 0
    let f₀ : (Fin (k + 1) → ℝ) → G := (fun s => lieExp (I := I) (G := G) (s • X 0)) ∘ proj0
    let f₁ : (Fin (k + 1) → ℝ) → G :=
      secondKindExp (I := I) (G := G) (X ∘ Fin.succ) ∘ finSuccCLM k
    have hf₀ : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) I f₀ 0
        (((1 : ℝ →L[ℝ] ℝ).smulRight (T (X 0))).comp proj0) :=
      HasMFDerivAt.comp 0 (hasMFDerivAt_lieExp_smul_zero (I := I) (G := G) (X 0))
        proj0.hasFDerivAt.hasMFDerivAt
    have hf₁ : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) I f₁ 0
        ((secondKindExpDerivMap (I := I) (G := G) (X ∘ Fin.succ)).comp (finSuccCLM k)) :=
      HasMFDerivAt.comp 0 (ih (X ∘ Fin.succ)) (finSuccCLM k).hasFDerivAt.hasMFDerivAt
    have hmul : HasMFDerivAt (I.prod I) I (fun p : G × G => p.1 * p.2) (f₀ 0, f₁ 0)
        (mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (f₀ 0, f₁ 0)) :=
      ((contMDiff_mul I ∞).mdifferentiableAt (x := (f₀ 0, f₁ 0)) (by simp)).hasMFDerivAt
    have hcomp := HasMFDerivAt.comp 0 hmul (hf₀.prodMk hf₁)
    rw [show (fun p : G × G => p.1 * p.2) ∘ (fun t => (f₀ t, f₁ t)) =
        secondKindExp (I := I) (G := G) X from funext fun t => (secondKindExp_succ X t).symm]
      at hcomp
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
    have hf₀_val : f₀ 0 = 1 := by simp [f₀, proj0]
    have hf₁_val : f₁ 0 = 1 := by simp [f₁, finSuccCLM]
    have hmul_one : ∀ (u w' : GroupLieAlgebra I G),
        ((mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (f₀ 0, f₁ 0) ((u : E), (w' : E)) :
          TangentSpace I (f₀ 0 * f₁ 0)) : E) = (u : E) + (w' : E) := fun u w' => by
      have hq : ∀ p : G × G, p = (1, 1) →
          ((mfderiv (I.prod I) I (fun q : G × G => q.1 * q.2) p ((u : E), (w' : E)) :
            TangentSpace I (p.1 * p.2)) : E) = (u : E) + (w' : E) := by
        rintro p rfl
        exact congrArg (fun z : GroupLieAlgebra I G => (z : E)) (mfderiv_mul_apply_one u w')
      exact hq _ (by simp [hf₀_val, hf₁_val])
    have hcast : ∀ y : G, y = 1 → ∀ w' : TangentSpace I y,
        ((tangentSpaceCast I 1 y w' : TangentSpace I y) : E) = (w' : E) := by
      rintro y rfl w'; rfl
    let w : Fin (k + 1) → ℝ := NormedSpace.fromTangentSpace (0 : Fin (k + 1) → ℝ) v
    let u : GroupLieAlgebra I G := w 0 • T (X 0)
    let w' : GroupLieAlgebra I G := T (∑ i : Fin k, w i.succ • X i.succ)
    change ((mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (f₀ 0, f₁ 0)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (T (X 0))).comp proj0 v,
         ((secondKindExpDerivMap (I := I) (G := G) (X ∘ Fin.succ)).comp (finSuccCLM k)) v) :
        TangentSpace I (f₀ 0 * f₁ 0)) : E) =
      ((secondKindExpDerivMap (I := I) (G := G) X v :
        TangentSpace I (secondKindExp (I := I) (G := G) X 0)) : E)
    have harg1 : ((((1 : ℝ →L[ℝ] ℝ).smulRight (T (X 0))).comp proj0 v :
        TangentSpace I (f₀ 0)) : E) = (u : E) := by
      simp [proj0, u, w, NormedSpace.fromTangentSpace]; rfl
    have harg2 : ((((secondKindExpDerivMap (I := I) (G := G) (X ∘ Fin.succ)).comp
        (finSuccCLM k)) v : TangentSpace I (f₁ 0)) : E) = (w' : E) :=
      hcast _ (secondKindExp_zero (I := I) (G := G) (X ∘ Fin.succ)) w'
    have hpair : ((((1 : ℝ →L[ℝ] ℝ).smulRight (T (X 0))).comp proj0 v : TangentSpace I (f₀ 0)),
        (((secondKindExpDerivMap (I := I) (G := G) (X ∘ Fin.succ)).comp (finSuccCLM k)) v :
          TangentSpace I (f₁ 0))) = ((u : E), (w' : E)) :=
      Prod.ext harg1 harg2
    have hmf_eq : ((mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (f₀ 0, f₁ 0)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (T (X 0))).comp proj0 v,
         ((secondKindExpDerivMap (I := I) (G := G) (X ∘ Fin.succ)).comp (finSuccCLM k)) v) :
        TangentSpace I (f₀ 0 * f₁ 0)) : E) = (u : E) + (w' : E) :=
      (congrArg (fun p => ((mfderiv (I.prod I) I (fun q : G × G => q.1 * q.2)
          (f₀ 0, f₁ 0) p : TangentSpace I (f₀ 0 * f₁ 0)) : E)) hpair).trans (hmul_one u w')
    have hsumE : ((u + w' : GroupLieAlgebra I G) : E) =
        ((T (∑ i : Fin (k + 1), w i • X i) : GroupLieAlgebra I G) : E) := by
      change ((w 0 • T (X 0) + T (∑ i : Fin k, w i.succ • X i.succ) : GroupLieAlgebra I G) : E) = _
      rw [Fin.sum_univ_succ, map_add, map_smul]
    have hrhs : ((secondKindExpDerivMap (I := I) (G := G) X v :
        TangentSpace I (secondKindExp (I := I) (G := G) X 0)) : E) =
        ((u + w' : GroupLieAlgebra I G) : E) := by
      rw [secondKindExpDerivMap_apply]
      exact (hcast _ (secondKindExp_zero (I := I) (G := G) X) _).trans hsumE.symm
    exact hmf_eq.trans hrhs.symm

/-- Derivative at `0` of `secondKindExp` along the `i`-th coordinate ray equals `X i`. -/
theorem hasMFDerivAt_secondKindExp_single_zero {k : ℕ}
    (X : Fin k → LeftInvariantDerivation I G) (i : Fin k) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s : ℝ => secondKindExp (I := I) (G := G) X (Pi.single i s : Fin k → ℝ)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (X i))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [show (fun s : ℝ => secondKindExp (I := I) (G := G) X (Pi.single i s : Fin k → ℝ)) =
      fun s : ℝ => lieExp (I := I) (G := G) (s • X i) from funext (secondKindExp_single X i)]
  exact hasMFDerivAt_lieExp_smul_zero (I := I) (G := G) (X i)

/-- When `B` is a basis of `LeftInvariantDerivation I G`, the differential `secondKindExpDerivMap B`
as a continuous linear equivalence `(Fin k → ℝ) ≃L[ℝ] TangentSpace I (secondKindExp B 0)`. -/
def secondKindExpMFDerivEquiv {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G)) :
    TangentSpace 𝓘(ℝ, Fin k → ℝ) (0 : Fin k → ℝ) ≃L[ℝ]
      TangentSpace I (secondKindExp (I := I) (G := G) B 0) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let eDer : LeftInvariantDerivation I G ≃L[ℝ] GroupLieAlgebra I G :=
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toContinuousLinearEquiv
  (NormedSpace.fromTangentSpace (0 : Fin k → ℝ)).trans
    ((B.equivFun.symm.toContinuousLinearEquiv.trans eDer).trans
      (tangentSpaceCast I (1 : G) (secondKindExp (I := I) (G := G) B 0)))

/-- Defining formula for `secondKindExpMFDerivEquiv`. -/
theorem secondKindExpMFDerivEquiv_def {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G))
    (v : TangentSpace 𝓘(ℝ, Fin k → ℝ) (0 : Fin k → ℝ)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExpMFDerivEquiv (I := I) (G := G) B v =
      secondKindExpDerivMap (I := I) (G := G) B v := by
  simp [secondKindExpMFDerivEquiv, Module.Basis.equivFun_symm_apply, secondKindExpDerivMap_apply]

/-- Applying `secondKindExpMFDerivEquiv` recovers `secondKindExpDerivMap`. -/
@[simp]
theorem secondKindExpMFDerivEquiv_apply {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G))
    (v : TangentSpace 𝓘(ℝ, Fin k → ℝ) (0 : Fin k → ℝ)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    secondKindExpMFDerivEquiv (I := I) (G := G) B v =
      secondKindExpDerivMap (I := I) (G := G) B v :=
  secondKindExpMFDerivEquiv_def B v

/-- **Canonical coordinates of the second kind.** For any basis `B` of the Lie algebra,
`secondKindExp B` is a `C^∞` local diffeomorphism at `0 : Fin k → ℝ`. -/
theorem isLocalDiffeomorphAt_secondKindExp_zero {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin k → ℝ) I ∞ (secondKindExp (I := I) (G := G) B) 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (s := Set.univ) (e := secondKindExpMFDerivEquiv (I := I) (G := G) B)
    (contMDiff_secondKindExp (I := I) (G := G) B).contMDiffOn
    isOpen_univ (Set.mem_univ 0) BoundarylessManifold.isInteriorPoint (by simp) ?_
  ext v
  rw [(hasMFDerivAt_secondKindExp_zero (I := I) (G := G) B).mfderiv]
  simp only [ContinuousLinearEquiv.coe_coe, secondKindExpMFDerivEquiv_apply]

/-- Smooth local inverse (canonical coordinates of the second kind) near `1 : G`, together with
its local inverse equations and partial derivatives at `1`. -/
theorem exists_localInverse_secondKindExp {k : ℕ}
    (B : Module.Basis (Fin k) ℝ (LeftInvariantDerivation I G)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, Fin k → ℝ) G (Fin k → ℝ) ∞,
      (1 : G) ∈ Φ.source ∧ 0 ∈ Φ.target ∧ Φ 1 = 0 ∧
        (∀ g ∈ Φ.source, secondKindExp (I := I) (G := G) B (Φ g) = g) ∧
        (∀ t ∈ Φ.target, Φ (secondKindExp (I := I) (G := G) B t) = t) ∧
        (∀ i j : Fin k, HasDerivAt
          (fun s : ℝ => Φ (lieExp (I := I) (G := G) (s • B j)) i)
          (if i = j then 1 else 0) 0) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hloc := isLocalDiffeomorphAt_secondKindExp_zero (I := I) (G := G) B
  let Φ := hloc.localInverse
  have h0 : (0 : Fin k → ℝ) ∈ Φ.target := hloc.localInverse_mem_target
  refine ⟨Φ, by simpa [secondKindExp_zero] using hloc.localInverse_mem_source, h0,
    by simpa [secondKindExp_zero] using hloc.localInverse_left_inv h0,
    fun g hg => hloc.localInverse_right_inv hg,
    fun t ht => hloc.localInverse_left_inv ht, fun i j => ?_⟩
  have hcomp : (fun s : ℝ => Φ (lieExp (I := I) (G := G) (s • B j)) i) =ᶠ[𝓝 0]
      fun s : ℝ => (Pi.single j s : Fin k → ℝ) i := by
    have hsing : Continuous (fun s : ℝ => (Pi.single j s : Fin k → ℝ)) :=
      (LinearMap.single ℝ (fun _ : Fin k => ℝ) j).continuous_of_finiteDimensional
    filter_upwards [hsing.continuousAt.preimage_mem_nhds
      (by simpa using Φ.open_target.mem_nhds h0)] with s hs
    rw [← secondKindExp_single (I := I) (G := G) B j s, hloc.localInverse_left_inv hs]
  have hd : HasDerivAt (fun s : ℝ => (Pi.single j s : Fin k → ℝ) i)
      (if i = j then (1 : ℝ) else 0) 0 := by
    by_cases hij : i = j
    · subst hij; simpa using (hasDerivAt_id' (0 : ℝ))
    · simpa [Pi.single_eq_of_ne hij, hij] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  exact hd.congr_of_eventuallyEq hcomp

end SecondKind

/-! ### 2. Right Logarithmic Derivatives, Action Differentiation, and Global Uniqueness -/

section RightLogDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The right logarithmic derivative `δ^R(g)_t = d(R_{g(t)⁻¹})_{g(t)}(g'(t)) ∈ GroupLieAlgebra I G`
of a curve `g : ℝ → G` at `t : ℝ`. -/
def rightLogDeriv (g : ℝ → G) (t : ℝ) : GroupLieAlgebra I G :=
  mfderiv I I (fun x : G => x * (g t)⁻¹) (g t)
    (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)))

/-- Defining formula for `rightLogDeriv`. -/
theorem rightLogDeriv_def (g : ℝ → G) (t : ℝ) :
    rightLogDeriv (I := I) g t =
      mfderiv I I (fun x : G => x * (g t)⁻¹) (g t)
        (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) := rfl

/-- Evaluation rule for `rightLogDeriv`. -/
theorem rightLogDeriv_apply (g : ℝ → G) (t : ℝ) :
    rightLogDeriv (I := I) g t =
      mfderiv I I (fun x : G => x * (g t)⁻¹) (g t)
        (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) := rfl

/-- Right logarithmic derivative of the constant curve is zero. -/
@[simp]
theorem rightLogDeriv_const (c : G) (t : ℝ) :
    rightLogDeriv (I := I) (fun _ : ℝ => c) t = 0 := by
  simp [rightLogDeriv_apply, mfderiv_const]; rfl

variable [LieGroup I ∞ G]

/-- Recovering the curve's velocity from its right logarithmic derivative:
`g'(t) = d(R_{g(t)})_1(δ^R(g)_t) = (δ^R(g)_t)^R_{g(t)}`. -/
theorem mulRightInvariantVectorField_rightLogDeriv (g : ℝ → G) (t : ℝ) :
    mulRightInvariantVectorField (I := I) (rightLogDeriv (I := I) g t) (g t) =
      mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)) := by
  rw [mulRightInvariantVectorField_apply, rightLogDeriv_apply]
  have hid : ((fun x : G => x * g t) ∘ fun x : G => x * (g t)⁻¹) = id := funext fun x => by simp
  have hm := mfderiv_comp_apply_of_eq (g t)
    ((contMDiff_mul_right (I := I) (n := ∞) (a := g t)).mdifferentiableAt (by simp))
    ((contMDiff_mul_right (I := I) (n := ∞) (a := (g t)⁻¹)).mdifferentiableAt (by simp))
    (mul_inv_cancel (g t))
    (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)))
  rw [← hm, hid, mfderiv_id, ContinuousLinearMap.id_apply]

/-- When `g` is differentiable at `t`, its manifold derivative at `t` is the right-invariant vector
field of `rightLogDeriv g t`. -/
theorem hasMFDerivAt_of_rightLogDeriv {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I g t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulRightInvariantVectorField (I := I) (rightLogDeriv (I := I) g t) (g t))) := by
  refine hg.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun s => ?_)
  have h1 : s = (NormedSpace.fromTangentSpace t s) •
      (NormedSpace.fromTangentSpace t).symm (1 : ℝ) := by
    apply (NormedSpace.fromTangentSpace t).injective; simp
  conv_lhs => rw [h1, map_smul]
  rw [mulRightInvariantVectorField_rightLogDeriv]; rfl

/-- **Product rule for right logarithmic derivatives.** For curves `g, h : ℝ → G` differentiable at
`t`, `δ^R(g · h)_t = δ^R(g)_t + Ad_{g(t)}(δ^R(h)_t)`. -/
theorem rightLogDeriv_mul {g h : ℝ → G} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) (hh : MDifferentiableAt 𝓘(ℝ, ℝ) I h t) :
    rightLogDeriv (I := I) (fun s => g s * h s) t =
      rightLogDeriv (I := I) g t +
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (g t)
          (rightLogDeriv (I := I) h t) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let u := mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))
  let v := mfderiv 𝓘(ℝ, ℝ) I h t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))
  have hprod := HasMFDerivAt.comp t
    ((contMDiff_mul I ∞).mdifferentiableAt (x := (g t, h t)) (by simp)).hasMFDerivAt
    (hg.hasMFDerivAt.prodMk hh.hasMFDerivAt)
  have hderiv : mfderiv 𝓘(ℝ, ℝ) I (fun s => g s * h s) t
      ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)) =
      mfderiv I I (· * h t) (g t) u + mfderiv I I (g t * ·) (h t) v := by
    have hp1 := DFunLike.congr_fun hprod.mfderiv ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))
    have htan := congrArg (fun z : TangentBundle I G => z.snd)
      (tangentMap_mul_prod_apply (I := I) (G := G)
        (⟨g t, u⟩ : TangentBundle I G) (⟨h t, v⟩ : TangentBundle I G))
    exact (congrArg (fun z : TangentSpace I (g t * h t) => (z : E)) hp1).trans htan
  have hR_diff : MDifferentiableAt I I (fun x : G => x * (g t * h t)⁻¹) (g t * h t) :=
    (contMDiff_mul_right (I := I) (n := ∞) (a := (g t * h t)⁻¹)).mdifferentiableAt (by simp)
  rw [rightLogDeriv_apply, hderiv, map_add]
  congr 1
  · have hc := mfderiv_comp_apply_of_eq (g t) hR_diff
      ((contMDiff_mul_right (I := I) (n := ∞) (a := h t)).mdifferentiableAt (by simp)) rfl u
    rw [← hc, show (fun x : G => x * (g t * h t)⁻¹) ∘ (· * h t) = fun x : G => x * (g t)⁻¹ from
      funext fun x => by simp [mul_assoc]]; rfl
  · have hC1 : MDifferentiableAt I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) (g t)) 1 :=
      ((TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) (g t)).contMDiff.mdifferentiable (by simp)) 1
    have hc1 := mfderiv_comp_apply_of_eq (h t) hR_diff
      ((contMDiff_mul_left (I := I) (n := ∞) (a := g t)).mdifferentiableAt (by simp)) rfl v
    have hc2 := mfderiv_comp_apply_of_eq (h t) hC1
      ((contMDiff_mul_right (I := I) (n := ∞) (a := (h t)⁻¹)).mdifferentiableAt (by simp))
      (mul_inv_cancel (h t)) v
    rw [← hc1, show (fun x : G => x * (g t * h t)⁻¹) ∘ (g t * ·) =
      TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) (g t) ∘ fun x : G => x * (h t)⁻¹ from
      funext fun x => by simp [TauCeti.Lie.conjDiffeomorph_apply, mul_assoc],
      hc2, TauCeti.Lie.adjointContinuousLinearMap_apply]; rfl

/-- **Inversion rule for right logarithmic derivatives.** -/
theorem rightLogDeriv_inv {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) :
    rightLogDeriv (I := I) (fun s => (g s)⁻¹) t =
      - TauCeti.Lie.adjointContinuousLinearMap (I := I) (g t)⁻¹
        (rightLogDeriv (I := I) g t) := by
  have hinv : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => (g s)⁻¹) t :=
    ((_root_.contMDiff_inv I ∞).mdifferentiableAt (x := g t) (by simp)).comp t hg
  have hmul := rightLogDeriv_mul (I := I) hinv hg
  rw [show (fun s => (g s)⁻¹ * g s) = fun _ => (1 : G) from
    funext fun s => inv_mul_cancel (g s), rightLogDeriv_const] at hmul
  exact eq_neg_of_add_eq_zero_left hmul.symm

/-- **Difference formula for right logarithmic derivatives.** -/
theorem rightLogDeriv_inv_mul {g₁ g₂ : ℝ → G} {t : ℝ}
    (hg₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I g₁ t) (hg₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I g₂ t) :
    rightLogDeriv (I := I) (fun s => (g₁ s)⁻¹ * g₂ s) t =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (g₁ t)⁻¹
        (rightLogDeriv (I := I) g₂ t - rightLogDeriv (I := I) g₁ t) := by
  have hinv : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => (g₁ s)⁻¹) t :=
    ((_root_.contMDiff_inv I ∞).mdifferentiableAt (x := g₁ t) (by simp)).comp t hg₁
  rw [rightLogDeriv_mul hinv hg₂, rightLogDeriv_inv hg₁, map_sub, neg_add_eq_sub]

/-- **Naturality of right logarithmic derivatives under smooth Lie group homomorphisms.** -/
theorem rightLogDeriv_comp_hom
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') {g : ℝ → G} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) :
    rightLogDeriv (I := I') (fun s => φ (g s)) t =
      mfderiv I I' φ 1 (rightLogDeriv (I := I) g t) := by
  have hφ_g : MDifferentiableAt I I' (⇑φ) (g t) :=
    φ.contMDiff_toFun.mdifferentiableAt (by simp)
  have hcomp_curve := mfderiv_comp_apply t hφ_g hg ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))
  have hL := mfderiv_comp_apply_of_eq (g t)
    ((contMDiff_mul_right (I := I') (n := ∞) (a := (φ (g t))⁻¹)).mdifferentiableAt (by simp))
    hφ_g rfl (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)))
  have hφ_1 : MDifferentiableAt I I' (⇑φ) 1 :=
    φ.contMDiff_toFun.mdifferentiableAt (x := 1) (by simp)
  have hR := mfderiv_comp_apply_of_eq (g t) hφ_1
    ((contMDiff_mul_right (I := I) (n := ∞) (a := (g t)⁻¹)).mdifferentiableAt (by simp))
    (mul_inv_cancel (g t))
    (mfderiv 𝓘(ℝ, ℝ) I g t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)))
  rw [rightLogDeriv_apply, rightLogDeriv_apply]
  change mfderiv I' I' (fun y : G' => y * (φ (g t))⁻¹) (φ (g t))
      (mfderiv 𝓘(ℝ, ℝ) I' (⇑φ ∘ g) t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) =
    mfderiv I I' (⇑φ) 1 (rightLogDeriv (I := I) g t)
  rw [hcomp_curve, ← hL, show (fun y : G' => y * (φ (g t))⁻¹) ∘ (⇑φ) =
    (⇑φ) ∘ fun x : G => x * (g t)⁻¹ from funext fun x => by simp [map_mul, map_inv]]
  exact hR

/-- **Right logarithmic derivative of a reparameterized exponential line.** -/
theorem rightLogDeriv_mulInvariantExp [CompleteSpace E]
    (v : GroupLieAlgebra I G) {c : ℝ → ℝ} {c' t : ℝ} (hc : HasDerivAt c c' t) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    rightLogDeriv (I := I) (fun s => mulInvariantExp (I := I) (G := G) (c s • v)) t =
      c' • v := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let γ : ℝ → G := fun s => mulInvariantExp (I := I) (G := G) (s • v)
  have hdiff_c : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c t := hc.differentiableAt.mdifferentiableAt
  have hdiff_γ : ∀ s : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := fun s =>
    (contMDiff_mulInvariantExp_smul (I := I) (G := G) v).mdifferentiable (by simp) s
  have hR : MDifferentiableAt I I (fun x : G => x * (γ (c t))⁻¹) (γ (c t)) :=
    (contMDiff_mul_right (I := I) (n := ∞) (a := (γ (c t))⁻¹)).mdifferentiableAt (by simp)
  have hc1 : mfderiv 𝓘(ℝ, ℝ) I ((fun x : G => x * (γ (c t))⁻¹) ∘ γ ∘ c) t
      ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)) =
      mfderiv I I (fun x : G => x * (γ (c t))⁻¹) (γ (c t))
        (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ c) t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) :=
    mfderiv_comp_apply t hR ((hdiff_γ (c t)).comp t hdiff_c)
      ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))
  have hexp0 : HasMFDerivAt 𝓘(ℝ, ℝ) I γ (c t - c t) ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    rw [sub_self]; exact hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) v
  have hcomp_v := DFunLike.congr_fun
    (HasMFDerivAt.comp t hexp0 (hc.sub_const (c t)).hasFDerivAt.hasMFDerivAt).mfderiv
    ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))
  have hshift : (fun x : G => x * (γ (c t))⁻¹) ∘ γ ∘ c = γ ∘ (fun s => c s - c t) :=
    funext fun s => by simp only [γ, Function.comp_apply, ← mulInvariantExp_neg, ← neg_smul,
      ← mulInvariantExp_add_smul, sub_eq_add_neg]
  rw [rightLogDeriv_apply]
  change ((mfderiv I I (fun x : G => x * (γ (c t))⁻¹) (γ (c t))
      (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ c) t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) :
      TangentSpace I (γ (c t) * (γ (c t))⁻¹)) : E) = ((c' • v : GroupLieAlgebra I G) : E)
  rw [← hc1, hshift, hcomp_v]
  change ((((1 : ℝ →L[ℝ] ℝ).smulRight v).comp (ContinuousLinearMap.toSpanSingleton ℝ c')
      ((NormedSpace.fromTangentSpace t).symm (1 : ℝ)) :
      TangentSpace I (γ (c t - c t))) : E) = ((c' • v : GroupLieAlgebra I G) : E)
  change ((1 : ℝ →L[ℝ] ℝ) ((1 : ℝ) • c')) • (v : E) = c' • (v : E)
  rw [one_smul, one_apply_eq_self]

/-- **Action-curve differentiation formula.** For a smooth left action of `G` on `M` and a curve
`g : ℝ → G` differentiable at `t`, the orbit curve `s ↦ g s • x` is differentiable at `t` with
velocity `(δ^R(g)_t)_M(g(t) • x)`. -/
theorem hasMFDerivAt_action_curve
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    [ContMDiffSMul I I' 1 G M] {g : ℝ → G} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I' (fun s => g s • x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (fundamentalVectorField I' (rightLogDeriv (I := I) g t) (g t • x))) := by
  have horbit : HasMFDerivAt I I' (fun u : G => u • (g t • x)) (g t * (g t)⁻¹)
      (mfderiv I I' (fun u : G => u • (g t • x)) (g t * (g t)⁻¹)) := by
    rw [mul_inv_cancel]
    exact (ContMDiffSMul.mdifferentiableAt_smul_const (I := I) (I' := I') one_ne_zero
      (g t • x) 1).hasMFDerivAt
  have hfull := HasMFDerivAt.comp t horbit (HasMFDerivAt.comp t
    ((contMDiff_mul_right (I := I) (n := ∞) (a := (g t)⁻¹)).mdifferentiableAt
      (by simp)).hasMFDerivAt hg.hasMFDerivAt)
  rw [show ((fun u : G => u • (g t • x)) ∘ (fun z : G => z * (g t)⁻¹) ∘ g) = (fun s => g s • x)
    from funext fun s => by simp [mul_smul]] at hfull
  refine hfull.congr_mfderiv (ContinuousLinearMap.ext fun s => ?_)
  have h1 : s = (NormedSpace.fromTangentSpace t s) •
      (NormedSpace.fromTangentSpace t).symm (1 : ℝ) := by
    apply (NormedSpace.fromTangentSpace t).injective; simp
  conv_lhs => rw [h1, map_smul]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (NormedSpace.fromTangentSpace t s) •
    (mfderiv I I' (fun u : G => u • g t • x) (g t * (g t)⁻¹) (rightLogDeriv (I := I) g t)) =
    (NormedSpace.fromTangentSpace t s) •
      fundamentalVectorField I' (rightLogDeriv (I := I) g t) (g t • x)
  have hcast : ∀ u : G, u = 1 → ∀ w : GroupLieAlgebra I G,
      mfderiv I I' (fun z : G => z • (g t • x)) u w =
        fundamentalVectorField I' w (g t • x) := by
    rintro u rfl w; exact (fundamentalVectorField_apply w (g t • x)).symm
  rw [hcast _ (mul_inv_cancel (g t))]
  rfl

/-- **Product action-curve differentiation formula.** -/
theorem hasMFDerivAt_action_mul_curve
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    [ContMDiffSMul I I' 1 G M] {g h : ℝ → G} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) (hh : MDifferentiableAt 𝓘(ℝ, ℝ) I h t) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I' (fun s => (g s * h s) • x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (fundamentalVectorField I'
          (rightLogDeriv (I := I) g t +
            TauCeti.Lie.adjointContinuousLinearMap (I := I) (g t)
              (rightLogDeriv (I := I) h t))
          ((g t * h t) • x))) := by
  have hgh : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => g s * h s) t :=
    ((contMDiff_mul I ∞).mdifferentiableAt (x := (g t, h t)) (by simp)).comp t (hg.prodMk hh)
  simpa only [rightLogDeriv_mul hg hh] using hasMFDerivAt_action_curve (I := I) (I' := I') hgh x

/-- **Global uniqueness for non-autonomous right-invariant ODEs on `G`.** If two differentiable
curves on `ℝ` have the same right logarithmic derivative everywhere and agree at one time `t₀`,
they agree identically on `ℝ`. -/
theorem eq_of_rightLogDeriv_eq {g₁ g₂ : ℝ → G}
    (hg₁ : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I g₁ t)
    (hg₂ : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I g₂ t)
    (hderiv : ∀ t : ℝ, rightLogDeriv (I := I) g₁ t = rightLogDeriv (I := I) g₂ t)
    {t₀ : ℝ} (h0 : g₁ t₀ = g₂ t₀) :
    ∀ t : ℝ, g₁ t = g₂ t := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let η : ℝ → G := fun t => (g₁ t)⁻¹ * g₂ t
  have hη_mdiff : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I η t := fun t =>
    ((contMDiff_mul I ∞).mdifferentiableAt (x := ((g₁ t)⁻¹, g₂ t)) (by simp)).comp t
      ((((_root_.contMDiff_inv I ∞).mdifferentiableAt (x := g₁ t) (by simp)).comp t (hg₁ t)).prodMk
        (hg₂ t))
  have hη_zero : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) I η t 0 := fun t => by
    have hlog := rightLogDeriv_inv_mul (I := I) (hg₁ t) (hg₂ t)
    rw [hderiv t, sub_self, map_zero] at hlog
    have hmf := hasMFDerivAt_of_rightLogDeriv (I := I) (hη_mdiff t)
    have hzero : mulRightInvariantVectorField (I := I) (0 : GroupLieAlgebra I G) (η t) = 0 := by
      rw [mulRightInvariantVectorField_apply, map_zero]; rfl
    rw [hlog, hzero] at hmf
    have hsmul : (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace I (η t)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight 0 := (ContinuousLinearMap.smulRight_zero (1 : ℝ →L[ℝ] ℝ)).symm
    rw [hsmul]
    exact hmf
  have hS_clopen : IsClopen {t : ℝ | η t = 1} := by
    refine ⟨isClosed_eq (continuous_iff_continuousAt.mpr fun t => (hη_mdiff t).continuousAt)
      continuous_const, isOpen_iff_mem_nhds.mpr fun t₁ (ht₁ : η t₁ = 1) => ?_⟩
    have hsrc : η ⁻¹' (extChartAt I (1 : G)).source ∈ 𝓝 t₁ :=
      (hη_mdiff t₁).continuousAt.preimage_mem_nhds
        (by simpa [ht₁] using extChartAt_source_mem_nhds (I := I) (1 : G))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsrc
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun t ht => ?_⟩
    let φ : ℝ → E := fun r => extChartAt I (1 : G) (η r)
    have hderiv_ball : ∀ s ∈ Metric.ball t₁ ε, HasDerivAt φ 0 s := fun s hs => by
      have hs_src : η s ∈ (chartAt H (1 : G)).source :=
        (extChartAt_source I (1 : G)) ▸ hball hs
      have hc := HasMFDerivAt.comp s
        (mdifferentiableAt_extChartAt (I := I) (x := (1 : G)) hs_src).hasMFDerivAt
        (hη_zero s)
      rw [ContinuousLinearMap.comp_zero] at hc
      have hf : HasFDerivAt φ (0 : ℝ →L[ℝ] E) s := hc.hasFDerivAt
      exact hasDerivAt_iff_hasFDerivAt.mpr (by simpa using hf)
    have hconst_ball : φ t = φ t₁ :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_ball t₁ ε)
        (fun s hs => (hderiv_ball s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hderiv_ball s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            ((Metric.isOpen_ball : IsOpen (Metric.ball t₁ ε)).uniqueDiffOn s hs)]
          simp)
        ht (Metric.mem_ball_self hε)
    calc η t = (extChartAt I (1 : G)).symm (φ t) :=
          ((extChartAt I (1 : G)).left_inv (hball ht)).symm
      _ = (extChartAt I (1 : G)).symm (φ t₁) := by rw [hconst_ball]
      _ = η t₁ := (extChartAt I (1 : G)).left_inv (hball (Metric.mem_ball_self hε))
      _ = 1 := ht₁
  have huniv : {t : ℝ | η t = 1} = Set.univ := hS_clopen.eq_univ ⟨t₀, by simp [η, h0]⟩
  intro t
  have h1 : η t = 1 := by change t ∈ {t : ℝ | η t = 1}; rw [huniv]; trivial
  exact inv_mul_eq_one.mp h1

end RightLogDeriv

end LieGroup
