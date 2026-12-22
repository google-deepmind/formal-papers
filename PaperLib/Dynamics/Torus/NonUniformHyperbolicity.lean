module

public import PaperLib.Dynamics.Ergodic.SmoothPesin.RiemannianSurface
public import PaperLib.Dynamics.Torus.Automorphism
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.Algebra.BigOperators.Finprod

import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Covering Endomorphisms and Non-Uniform Hyperbolicity on the Two-Torus

This module develops the fiber-averaged backward logarithmic expansion framework for conservative
covering endomorphisms of the two-dimensional unit additive torus
$\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$, establishes conservative covering and non-uniform
hyperbolicity criteria for integer matrix endomorphisms under standard Lean axioms, and verifies
that the identity diffeomorphism fails both positive toral fiber expansion and non-uniform
hyperbolicity.

## Main definitions

- `PaperLib.UnitAddTorus.IsConservativeCoveringEndo`: `C^r` local diffeomorphisms of
  `UnitAddTorus (Fin 2)` preserving normalized Haar `volume` and admitting a continuous lift
  `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` equivariant under an integer matrix
  `E : Matrix (Fin 2) (Fin 2) ℤ`.
- `PaperLib.Dynamics.tangentInvMap`: pointwise inverse of `mfderiv I I g y` at regular points.
- `PaperLib.Dynamics.torusDerivLin`: coordinate differential of
  `g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` as a continuous linear map
  `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)`.
- `PaperLib.Dynamics.torusFiberExpansionStep`, `PaperLib.Dynamics.torusFiberExpansionRate`,
  `PaperLib.Dynamics.HasPositiveToralExpansion`, `PaperLib.Dynamics.torusDetExpansionRate`, and
  `PaperLib.Dynamics.HasWeakPositiveToralExpansion`: the `n`-step fiber-averaged logarithmic
  backward expansion `∑_{y ∈ f⁻ⁿ(x)} |det D_y fⁿ|⁻¹ log ‖(D_y fⁿ)⁻¹ v‖` and asymptotic rates
  `C_X(f)` and `C_det(f)` with respect to the Riemannian tangent norm on `UnitAddTorus (Fin 2)`.
  These are the quantities `I(x, v; fⁿ)`, `C_χ(f)`, and `C_det(f)` of Andersson, Carrasco, and
  Saghin (2025), and the two conditions define their sets `𝒰` and `𝒰₁`.

## Main results

- `PaperLib.UnitAddTorus.isConservativeCoveringEndo_matrixEndomorphism`: every integer matrix
  `A : Matrix (Fin 2) (Fin 2) ℤ` with `A.det ≠ 0` induces a conservative `C^r` covering
  endomorphism of `UnitAddTorus (Fin 2)` in homotopy class `A`.
- `PaperLib.Dynamics.isManifoldNonUniformlyHyperbolic_matrixEndomorphism`: if `A.det ≠ 0` and
  `(1 + A.det) ^ 2 < A.trace ^ 2`, then `_root_.UnitAddTorus.matrixEndomorphism A` is
  non-uniformly hyperbolic with respect to normalized Haar `volume`.
- `PaperLib.Dynamics.not_hasPositiveToralExpansion_id_unitAddTorus` and
  `PaperLib.Dynamics.not_isManifoldNonUniformlyHyperbolic_id_unitAddTorus`: the identity map
  `id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` fails `HasPositiveToralExpansion` and
  `IsManifoldNonUniformlyHyperbolic`.

## References

- M. Andersson, P. D. Carrasco, and R. Saghin (2025), *Non-uniformly hyperbolic endomorphisms*,
  Compositio Mathematica **161**, 1313–1356
  (DOI: `10.1112/s0010437x2500702x`, arXiv: `2206.08295`).
- L. Barreira and Ya. B. Pesin (2007), *Nonuniform Hyperbolicity*, Encyclopedia of Mathematics and
  its Applications **115**, Cambridge University Press, Cambridge
  (DOI: `10.1017/cbo9781107326026`, ISBN `978-0-521-83258-8`).
- M. Viana (2014), *Lectures on Lyapunov Exponents*, Cambridge University Press
  (DOI: `10.1017/cbo9781139976602`).
* Victor Janeiro, *Existence of robust non-uniformly hyperbolic endomorphism in homotopy
  classes*, arXiv:2301.02180 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib

/-! ### 1. Conservative covering endomorphisms and matrix endomorphism criterion -/

namespace UnitAddTorus

open _root_.UnitAddTorus

/-- **Conservative `C^r` covering endomorphism of `UnitAddTorus (Fin 2)` in homotopy class `E`**:
`f` is `C^r` (`ContMDiff`), is a local diffeomorphism (`Bijective (mfderiv _ _ f x)` for all `x`),
preserves normalized Haar `volume`, and admits a continuous lift `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)`
intertwining integer translations with multiplication by `E : Matrix (Fin 2) (Fin 2) ℤ`. -/
@[expose]
def IsConservativeCoveringEndo (r : WithTop ℕ∞) (E : Matrix (Fin 2) (Fin 2) ℤ)
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) : Prop :=
  ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) r f ∧
  (∀ x : UnitAddTorus (Fin 2),
    Function.Bijective
      (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x)) ∧
  MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
    (volume : Measure (UnitAddTorus (Fin 2))) ∧
  ∃ F : (Fin 2 → ℝ) → (Fin 2 → ℝ),
    Continuous F ∧
    (∀ z : Fin 2 → ℝ, f (torusMk z) = torusMk (F z)) ∧
    ∀ (z : Fin 2 → ℝ) (m : Fin 2 → ℤ),
      F (z + fun i ↦ (m i : ℝ)) = F z + (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ))

/-- Definitional unfolding of `PaperLib.UnitAddTorus.IsConservativeCoveringEndo`. -/
lemma isConservativeCoveringEndo_def (r : WithTop ℕ∞) (E : Matrix (Fin 2) (Fin 2) ℤ)
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) :
    IsConservativeCoveringEndo r E f =
      (ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) r f ∧
      (∀ x : UnitAddTorus (Fin 2),
        Function.Bijective
          (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x)) ∧
      MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      ∃ F : (Fin 2 → ℝ) → (Fin 2 → ℝ),
        Continuous F ∧
        (∀ z : Fin 2 → ℝ, f (torusMk z) = torusMk (F z)) ∧
        ∀ (z : Fin 2 → ℝ) (m : Fin 2 → ℤ),
          F (z + fun i ↦ (m i : ℝ)) = F z + (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ))) :=
  rfl

/-- Characterization of `PaperLib.UnitAddTorus.IsConservativeCoveringEndo`. -/
lemma isConservativeCoveringEndo_iff {r : WithTop ℕ∞} {E : Matrix (Fin 2) (Fin 2) ℤ}
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)} :
    IsConservativeCoveringEndo r E f ↔
      ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) r f ∧
      (∀ x : UnitAddTorus (Fin 2),
        Function.Bijective
          (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x)) ∧
      MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      ∃ F : (Fin 2 → ℝ) → (Fin 2 → ℝ),
        Continuous F ∧
        (∀ z : Fin 2 → ℝ, f (torusMk z) = torusMk (F z)) ∧
        ∀ (z : Fin 2 → ℝ) (m : Fin 2 → ℤ),
          F (z + fun i ↦ (m i : ℝ)) = F z + (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ)) :=
  Iff.rfl

private lemma contMDiff_matrixEndomorphism_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)
    (r : WithTop ℕ∞) :
    ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) r
      (_root_.UnitAddTorus.matrixEndomorphism A) := by
  refine contMDiff_pi_iff.2 fun i ↦ ?_
  simp only [matrixEndomorphism_apply]
  exact ContMDiff.sum fun j _ ↦
    (TauCeti.contMDiff_zsmul (I := 𝓘(ℝ)) _).comp contMDiff_apply

private lemma matrix_toLin_fin_two_bijective {M Minv : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : Minv * M = 1) (hR : M * Minv = 1) :
    Function.Bijective (Matrix.mulVecLin M) := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨Minv *ᵥ w, ?_⟩⟩
  · have h1 : M *ᵥ u = M *ᵥ v := huv
    calc u = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (Minv * M) *ᵥ u := by rw [hL]
      _ = Minv *ᵥ (M *ᵥ u) := (Matrix.mulVec_mulVec u Minv M).symm
      _ = Minv *ᵥ (M *ᵥ v) := by rw [h1]
      _ = (Minv * M) *ᵥ v := Matrix.mulVec_mulVec v Minv M
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v := by rw [hL]
      _ = v := Matrix.one_mulVec v
  · change M *ᵥ (Minv *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

private lemma mfderiv_matrixEndomorphism_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)
    (x : UnitAddTorus (Fin 2)) :
    mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
      (_root_.UnitAddTorus.matrixEndomorphism A) x =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A.map (Int.castRingHom ℝ))) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A.map (Int.castRingHom ℝ)))
  obtain ⟨z, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
  have hcomp :
      (_root_.UnitAddTorus.matrixEndomorphism A :
        UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) ∘ torusMk =
        torusMk ∘ L := by
    funext u
    simp only [Function.comp_apply, torusMk_def, matrixEndomorphism_coe, L,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  have hcov : HasMFDerivAt 𝓘(ℝ, Fin 2 → ℝ) (Manifold.unitTorusModel (Fin 2)) torusMk z
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) :=
    AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ (1 : ℝ)) z
  have hlift : HasMFDerivAt 𝓘(ℝ, Fin 2 → ℝ) (Manifold.unitTorusModel (Fin 2))
      ((_root_.UnitAddTorus.matrixEndomorphism A :
        UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) ∘ torusMk) z L := by
    rw [hcomp]
    exact ((AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ (1 : ℝ)) (L z)).comp z
      L.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp L)
  have hmd := (contMDiff_matrixEndomorphism_fin_two A 1).mdifferentiable one_ne_zero (torusMk z)
  have hc := mfderiv_comp z hmd hcov.mdifferentiableAt
  rw [hlift.mfderiv, hcov.mfderiv] at hc
  ext v
  exact (congrArg (fun f ↦ f v) hc).symm

/-- Every nonsingular integer matrix `A : Matrix (Fin 2) (Fin 2) ℤ` (`A.det ≠ 0`) induces a
conservative `C^r` covering endomorphism `_root_.UnitAddTorus.matrixEndomorphism A` of
`UnitAddTorus (Fin 2)` in homotopy class `A` for every regularity `r : WithTop ℕ∞`. -/
theorem isConservativeCoveringEndo_matrixEndomorphism (r : WithTop ℕ∞)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) :
    IsConservativeCoveringEndo r A (_root_.UnitAddTorus.matrixEndomorphism A) := by
  let Aℝ : Matrix (Fin 2) (Fin 2) ℝ := A.map (Int.castRingHom ℝ)
  let AInv : Matrix (Fin 2) (Fin 2) ℝ := (Aℝ.det)⁻¹ • Aℝ.adjugate
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin Aℝ)
  have hdet_ne : Aℝ.det ≠ 0 := by
    have hdet_eq : Aℝ.det = (A.det : ℝ) := by
      dsimp [Aℝ]
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp
    rw [hdet_eq]
    exact Int.cast_ne_zero.mpr hA
  have hmulL : AInv * Aℝ = 1 := by
    dsimp [AInv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  have hmulR : Aℝ * AInv = 1 := by
    dsimp [AInv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  refine ⟨contMDiff_matrixEndomorphism_fin_two A r, fun x ↦ ?_,
    _root_.UnitAddTorus.measurePreserving_matrixEndomorphism hA,
    ⟨L, L.continuous, fun z ↦ ?_, fun z m ↦ ?_⟩⟩
  · rw [mfderiv_matrixEndomorphism_fin_two]
    exact matrix_toLin_fin_two_bijective hmulL hmulR
  · simp only [torusMk_def, matrixEndomorphism_coe, L, Aℝ,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  · change Aℝ *ᵥ (z + fun i ↦ (m i : ℝ)) =
      Aℝ *ᵥ z + (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ))
    rw [Matrix.mulVec_add]
    rfl

example :
    IsConservativeCoveringEndo ω (Matrix.of ![![(3 : ℤ), 1], ![1, 1]])
      (_root_.UnitAddTorus.matrixEndomorphism (Matrix.of ![![(3 : ℤ), 1], ![1, 1]])) :=
  isConservativeCoveringEndo_matrixEndomorphism ω (by decide)

end UnitAddTorus

/-! ### 2. Fiber expansion rates and non-uniform hyperbolicity -/

namespace Dynamics

section FiberExpansion

/-- Pointwise inverse continuous linear map
`(D_y g)⁻¹ : TangentSpace I (g y) →L[ℝ] TangentSpace I y` when `mfderiv I I g y` is bijective on a
finite-dimensional real manifold `(M, I)`, and `0` otherwise. -/
@[expose]
noncomputable def tangentInvMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (g : M → M) (y : M) :
    TangentSpace I (g y) →L[ℝ] TangentSpace I y := by
  classical
  exact if h : Function.Bijective (mfderiv I I g y) then
    ((LinearEquiv.ofBijective (mfderiv I I g y).toLinearMap h).toContinuousLinearEquiv.symm :
      TangentSpace I (g y) →L[ℝ] TangentSpace I y)
  else 0

/-- Definitional unfolding of `PaperLib.Dynamics.tangentInvMap`. -/
lemma tangentInvMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (g : M → M) (y : M) :
    tangentInvMap I g y = by
      classical
      exact if h : Function.Bijective (mfderiv I I g y) then
        ((LinearEquiv.ofBijective (mfderiv I I g y).toLinearMap h).toContinuousLinearEquiv.symm :
          TangentSpace I (g y) →L[ℝ] TangentSpace I y)
      else 0 := rfl

/-- Left inverse property `(D_y g)⁻¹ ((D_y g) v) = v` when `mfderiv I I g y` is bijective. -/
@[simp]
theorem tangentInvMap_apply_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {g : M → M} {y : M}
    (hbij : Function.Bijective (mfderiv I I g y)) (v : TangentSpace I y) :
    tangentInvMap I g y ((mfderiv I I g y) v) = v := by
  rw [tangentInvMap_def]
  split_ifs
  exact (LinearEquiv.ofBijective (mfderiv I I g y).toLinearMap hbij).left_inv v

/-- Right inverse property `(D_y g) ((D_y g)⁻¹ w) = w` when `mfderiv I I g y` is bijective. -/
@[simp]
theorem mfderiv_apply_tangentInvMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {g : M → M} {y : M}
    (hbij : Function.Bijective (mfderiv I I g y)) (w : TangentSpace I (g y)) :
    (mfderiv I I g y) (tangentInvMap I g y w) = w := by
  rw [tangentInvMap_def]
  split_ifs
  exact (LinearEquiv.ofBijective (mfderiv I I g y).toLinearMap hbij).right_inv w

/-- Coordinate differential of `g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` at `x` viewed as
a continuous linear endomorphism `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)`. -/
@[expose]
noncomputable def torusDerivLin (g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))
    (x : UnitAddTorus (Fin 2)) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) g x).toLinearMap

/-- Definitional unfolding of `PaperLib.Dynamics.torusDerivLin`. -/
lemma torusDerivLin_def (g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))
    (x : UnitAddTorus (Fin 2)) :
    torusDerivLin g x =
      LinearMap.toContinuousLinearMap
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          g x).toLinearMap := rfl

/-- The `n`-step fiber-averaged logarithmic backward expansion
`∑_{y ∈ f⁻ⁿ(x)} |det D_y fⁿ|⁻¹ log ‖(D_y fⁿ)⁻¹ v‖` at `(x, v)` for a covering endomorphism
`f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` and tangent vector
`v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x`. -/
@[expose]
noncomputable def torusFiberExpansionStep
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) (n : ℕ)
    (x : UnitAddTorus (Fin 2))
    (v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x) : ℝ :=
  ∑ᶠ y ∈ (f^[n]) ⁻¹' {x},
    Real.log ‖(tangentInvMap (Manifold.unitTorusModel (Fin 2)) (f^[n]) y) v‖ /
      |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
        (f^[n]) y).toLinearMap.det|

/-- Definitional unfolding of `PaperLib.Dynamics.torusFiberExpansionStep`. -/
lemma torusFiberExpansionStep_def
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) (n : ℕ)
    (x : UnitAddTorus (Fin 2))
    (v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x) :
    torusFiberExpansionStep f n x v =
      ∑ᶠ y ∈ (f^[n]) ⁻¹' {x},
        Real.log ‖(tangentInvMap (Manifold.unitTorusModel (Fin 2)) (f^[n]) y) v‖ /
          |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            (f^[n]) y).toLinearMap.det| := rfl

/-- **Toral fiber expansion rate `C_X(f)`**: the supremum over `n ≥ 1` of uniform lower bounds
`r` on `(1 / n) * torusFiberExpansionStep f n x v` across all basepoints `x : UnitAddTorus (Fin 2)`
and Riemannian unit tangent vectors `v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x`
(`‖v‖ = 1`). -/
@[expose]
noncomputable def torusFiberExpansionRate
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
    ∀ (x : UnitAddTorus (Fin 2)) (v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x),
      ‖v‖ = 1 → (n : ℝ) * r ≤ torusFiberExpansionStep f n x v}

/-- Definitional unfolding of `PaperLib.Dynamics.torusFiberExpansionRate`. -/
lemma torusFiberExpansionRate_def
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) :
    torusFiberExpansionRate f =
      sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        ∀ (x : UnitAddTorus (Fin 2)) (v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x),
          ‖v‖ = 1 → (n : ℝ) * r ≤ torusFiberExpansionStep f n x v} := rfl

/-- Positivity `0 < torusFiberExpansionRate f` of the toral fiber expansion rate `C_X(f)`. -/
@[expose]
def HasPositiveToralExpansion
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) : Prop :=
  0 < torusFiberExpansionRate f

/-- Definitional unfolding of `PaperLib.Dynamics.HasPositiveToralExpansion`. -/
lemma hasPositiveToralExpansion_def
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) :
    HasPositiveToralExpansion f = (0 < torusFiberExpansionRate f) := rfl

/-- Characterization of `PaperLib.Dynamics.HasPositiveToralExpansion`. -/
@[simp, grind =]
lemma hasPositiveToralExpansion_iff
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)} :
    HasPositiveToralExpansion f ↔ 0 < torusFiberExpansionRate f := Iff.rfl

/-- Asymptotic Jacobian expansion rate
`C_det(f) = sup_{n ≥ 1} (1 / n) inf_{x ∈ 𝕋²} log |det D_x fⁿ|`. -/
@[expose]
noncomputable def torusDetExpansionRate
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∀ x : UnitAddTorus (Fin 2),
    (n : ℝ) * r ≤
      Real.log |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
        (f^[n]) x).toLinearMap.det|}

/-- Definitional unfolding of `PaperLib.Dynamics.torusDetExpansionRate`. -/
lemma torusDetExpansionRate_def
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) :
    torusDetExpansionRate f =
      sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∀ x : UnitAddTorus (Fin 2),
        (n : ℝ) * r ≤
          Real.log |(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            (f^[n]) x).toLinearMap.det|} := rfl

/-- Weak positive fiber-expansion condition `-(1 / 2) * C_det(f) < C_X(f)`. -/
@[expose]
def HasWeakPositiveToralExpansion
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) : Prop :=
  -(1 / 2 : ℝ) * torusDetExpansionRate f < torusFiberExpansionRate f

/-- Definitional unfolding of `PaperLib.Dynamics.HasWeakPositiveToralExpansion`. -/
lemma hasWeakPositiveToralExpansion_def
    (f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) :
    HasWeakPositiveToralExpansion f =
      (-(1 / 2 : ℝ) * torusDetExpansionRate f < torusFiberExpansionRate f) := rfl

/-- Characterization of `PaperLib.Dynamics.HasWeakPositiveToralExpansion`. -/
@[simp, grind =]
lemma hasWeakPositiveToralExpansion_iff
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)} :
    HasWeakPositiveToralExpansion f ↔
      -(1 / 2 : ℝ) * torusDetExpansionRate f < torusFiberExpansionRate f := Iff.rfl

end FiberExpansion

private lemma norm_tangentSpace_unitAddTorus (y : UnitAddTorus (Fin 2)) (w : Fin 2 → ℝ) :
    @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _ w =
      Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
  refine (sq_eq_sq₀ (@norm_nonneg (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _ w)
    (Real.sqrt_nonneg _)).mp ?_
  exact (Manifold.norm_unitAddTorus_tangentSpace_sq y w).trans
    (by rw [Fin.sum_univ_two, Real.sq_sqrt (by positivity)])

private lemma norm_smul_tangentSpace_unitAddTorus (x y : UnitAddTorus (Fin 2)) (c : ℝ)
    (w : Fin 2 → ℝ) :
    @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _ (c • w) =
      |c| * @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) x) _ w := by
  rw [norm_tangentSpace_unitAddTorus, norm_tangentSpace_unitAddTorus]
  have hsq : (c • w) 0 ^ 2 + (c • w) 1 ^ 2 = c ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm_tangentSpace_ne_zero (x : UnitAddTorus (Fin 2)) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) :
    @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) x) _ v ≠ 0 := by
  rw [norm_tangentSpace_unitAddTorus]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    fin_cases i
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  exact (Real.sqrt_pos.mpr hpos).ne'

private lemma exists_eigenvector_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ)
    (hchar : μ ^ 2 - M.trace * μ + M.det = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  let a : ℝ := M 0 0
  let b : ℝ := M 0 1
  let c : ℝ := M 1 0
  let e : ℝ := M 1 1
  have htr : M.trace = a + e := by rw [Matrix.trace_fin_two]
  have hdet : M.det = a * e - b * c := by rw [Matrix.det_fin_two]
  rw [htr, hdet] at hchar
  by_cases h1 : b ≠ 0 ∨ μ - a ≠ 0
  · refine ⟨![b, μ - a], ?_, ?_⟩
    · intro hv
      have h0 : b = 0 := by simpa using congrFun hv 0
      have h1_eq : μ - a = 0 := by simpa using congrFun hv 1
      rcases h1 with hb | hma
      · exact hb h0
      · exact hma h1_eq
    · ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
        change a * b + b * (μ - a) = μ * b
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
        change c * b + e * (μ - a) = μ * (μ - a)
        linear_combination -hchar
  · push Not at h1
    rcases h1 with ⟨hb0, hma0⟩
    have ha : a = μ := (sub_eq_zero.mp hma0).symm
    by_cases h2 : c ≠ 0 ∨ μ - e ≠ 0
    · refine ⟨![μ - e, c], ?_, ?_⟩
      · intro hv
        have h0 : μ - e = 0 := by simpa using congrFun hv 0
        have h1_eq : c = 0 := by simpa using congrFun hv 1
        rcases h2 with hc | hme
        · exact hc h1_eq
        · exact hme h0
      · ext i
        fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
          change a * (μ - e) + b * c = μ * (μ - e)
          rw [ha, hb0, zero_mul, add_zero]
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
          change c * (μ - e) + e * c = μ * c
          ring
    · push Not at h2
      rcases h2 with ⟨hc0, _⟩
      refine ⟨![1, 0], ?_, ?_⟩
      · intro hv
        have h0 := congrFun hv 0
        simp at h0
      · ext i
        fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
          change a * 1 + b * 0 = μ * 1
          rw [ha, hb0]; ring
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
          change c * 1 + e * 0 = μ * 0
          rw [hc0]; ring

private lemma exists_hyperbolic_eigenvalues_fin_two {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A.det ≠ 0) (hhyp : (1 + A.det) ^ 2 < A.trace ^ 2) :
    let Aℝ : Matrix (Fin 2) (Fin 2) ℝ := A.map (Int.castRingHom ℝ)
    ∃ lamNeg lamPos : ℝ,
      lamNeg ≠ 0 ∧ |lamNeg| < 1 ∧ 1 < |lamPos| ∧
      lamNeg ^ 2 - Aℝ.trace * lamNeg + Aℝ.det = 0 ∧
      lamPos ^ 2 - Aℝ.trace * lamPos + Aℝ.det = 0 := by
  intro Aℝ
  let t : ℝ := Aℝ.trace
  let d : ℝ := Aℝ.det
  have ht : t = (A.trace : ℝ) := by
    dsimp [t, Aℝ]
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp
  have hd : d = (A.det : ℝ) := by
    dsimp [d, Aℝ]
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have hd_ne : d ≠ 0 := by
    rw [hd]
    exact Int.cast_ne_zero.mpr hdet
  have hhypℝ : (1 + d) ^ 2 < t ^ 2 := by
    rw [ht, hd]
    exact_mod_cast hhyp
  let Δ : ℝ := t ^ 2 - 4 * d
  have hΔ_gt : (1 - d) ^ 2 < Δ := by
    dsimp [Δ]
    linarith [hhypℝ, show (1 + d) ^ 2 - 4 * d = (1 - d) ^ 2 by ring]
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg (1 - d)) hΔ_gt
  let μ₁ : ℝ := (t - Real.sqrt Δ) / 2
  let μ₂ : ℝ := (t + Real.sqrt Δ) / 2
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hsum : μ₁ + μ₂ = t := by dsimp [μ₁, μ₂]; ring
  have hprod : μ₁ * μ₂ = d := by
    dsimp [μ₁, μ₂, Δ]
    linear_combination -hsq / 4
  have hroot₁ : μ₁ ^ 2 - t * μ₁ + d = 0 := by
    dsimp [μ₁, Δ]
    linear_combination hsq / 4
  have hroot₂ : μ₂ ^ 2 - t * μ₂ + d = 0 := by
    dsimp [μ₂, Δ]
    linear_combination hsq / 4
  have hμ₁_ne : μ₁ ≠ 0 := fun h ↦ hd_ne (by rw [← hprod, h, zero_mul])
  have hμ₂_ne : μ₂ ≠ 0 := fun h ↦ hd_ne (by rw [← hprod, h, mul_zero])
  have hfac : (μ₁ ^ 2 - 1) * (μ₂ ^ 2 - 1) < 0 := by
    have heq : (μ₁ ^ 2 - 1) * (μ₂ ^ 2 - 1) = (1 + d) ^ 2 - t ^ 2 := by
      linear_combination (μ₁ * μ₂ + d) * hprod - (μ₁ + μ₂ + t) * hsum + 2 * hprod
    linarith
  by_cases h1 : μ₁ ^ 2 < 1
  · have h2 : 1 < μ₂ ^ 2 := by nlinarith
    refine ⟨μ₁, μ₂, hμ₁_ne, ?_, ?_, hroot₁, hroot₂⟩
    · nlinarith [sq_abs μ₁, abs_nonneg μ₁]
    · nlinarith [sq_abs μ₂, abs_nonneg μ₂]
  · have h1gt : 1 < μ₁ ^ 2 := by
      by_contra hle
      have h1eq : μ₁ ^ 2 = 1 := le_antisymm (not_lt.mp hle) (not_lt.mp h1)
      rw [h1eq, sub_self, zero_mul] at hfac
      exact lt_irrefl 0 hfac
    have h2 : μ₂ ^ 2 < 1 := by nlinarith
    refine ⟨μ₂, μ₁, hμ₂_ne, ?_, ?_, hroot₂, hroot₁⟩
    · nlinarith [sq_abs μ₂, abs_nonneg μ₂]
    · nlinarith [sq_abs μ₁, abs_nonneg μ₁]

private lemma mulVec_map_pow_eigenvector (A : Matrix (Fin 2) (Fin 2) ℤ) (μ : ℝ)
    (v : Fin 2 → ℝ) (hv : (A.map (Int.castRingHom ℝ)) *ᵥ v = μ • v) (n : ℕ) :
    ((A ^ n).map (Int.castRingHom ℝ)) *ᵥ v = (μ ^ n) • v := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ']
    have hmap : ((A * A ^ k).map (Int.castRingHom ℝ)) =
        (A.map (Int.castRingHom ℝ)) * ((A ^ k).map (Int.castRingHom ℝ)) := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmap, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]

private lemma tendsto_eigenvector_lyapunov {A : Matrix (Fin 2) (Fin 2) ℤ}
    (x : UnitAddTorus (Fin 2)) {v : Fin 2 → ℝ} {μ : ℝ} (hμ : μ ≠ 0) (hv : v ≠ 0)
    (heig : (A.map (Int.castRingHom ℝ)) *ᵥ v = μ • v) :
    Tendsto
      (fun n : ℕ ↦
        Real.log (@norm (TangentSpace (Manifold.unitTorusModel (Fin 2))
          (((_root_.UnitAddTorus.matrixEndomorphism A)^[n]) x)) _
          ((mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            ((_root_.UnitAddTorus.matrixEndomorphism A)^[n]) x) v)) / (n : ℝ))
      atTop (𝓝 (Real.log |μ|)) := by
  have hv_tan : @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) x) _ v ≠ 0 :=
    norm_tangentSpace_ne_zero x hv
  have hnorm_n : ∀ n : ℕ, 1 ≤ n →
      Real.log (@norm (TangentSpace (Manifold.unitTorusModel (Fin 2))
        (((_root_.UnitAddTorus.matrixEndomorphism A)^[n]) x)) _
        ((mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          ((_root_.UnitAddTorus.matrixEndomorphism A)^[n]) x) v)) / (n : ℝ) =
      Real.log |μ| +
        Real.log (@norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) x) _ v) / (n : ℝ) := by
    intro n hn
    have hmf :
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          ((_root_.UnitAddTorus.matrixEndomorphism A)^[n]) x) v =
          ((A ^ n).map (Int.castRingHom ℝ)) *ᵥ v := by
      rw [_root_.UnitAddTorus.matrixEndomorphism_iterate,
        UnitAddTorus.mfderiv_matrixEndomorphism_fin_two]
      rfl
    rw [hmf, mulVec_map_pow_eigenvector A μ v heig n,
      norm_smul_tangentSpace_unitAddTorus x, abs_pow,
      Real.log_mul (pow_ne_zero n (abs_pos.mpr hμ).ne') hv_tan,
      Real.log_pow, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hlim : Tendsto
      (fun n : ℕ ↦ Real.log |μ| +
        Real.log (@norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) x) _ v) / (n : ℝ))
      atTop (𝓝 (Real.log |μ| + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlim
  exact hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hnorm_n n hn).symm)

/-- Every integer matrix `A : Matrix (Fin 2) (Fin 2) ℤ` satisfying `A.det ≠ 0` and
`(1 + A.det) ^ 2 < A.trace ^ 2` induces a non-uniformly hyperbolic toral endomorphism
`_root_.UnitAddTorus.matrixEndomorphism A` with respect to normalized Haar `volume` on
`UnitAddTorus (Fin 2)`. -/
theorem isManifoldNonUniformlyHyperbolic_matrixEndomorphism
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det ≠ 0)
    (hhyp : (1 + A.det) ^ 2 < A.trace ^ 2) :
    IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2))
      (_root_.UnitAddTorus.matrixEndomorphism A)
      (volume : Measure (_root_.UnitAddTorus (Fin 2))) := by
  let f := _root_.UnitAddTorus.matrixEndomorphism A
  have hcov := UnitAddTorus.isConservativeCoveringEndo_matrixEndomorphism 1 hdet
  refine ⟨hcov.1.mdifferentiable one_ne_zero, Eventually.of_forall fun x ↦ ?_⟩
  let Aℝ : Matrix (Fin 2) (Fin 2) ℝ := A.map (Int.castRingHom ℝ)
  obtain ⟨lamNeg, lamPos, hlamNeg_ne, hlamNeg_lt, hlamPos_gt, hcharNeg, hcharPos⟩ :=
    exists_hyperbolic_eigenvalues_fin_two hdet hhyp
  have hlamPos_ne : lamPos ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlamPos_gt
    linarith
  obtain ⟨vNeg, hvNeg_ne, heig_neg_one⟩ := exists_eigenvector_fin_two Aℝ lamNeg hcharNeg
  obtain ⟨vPos, hvPos_ne, heig_pos_one⟩ := exists_eigenvector_fin_two Aℝ lamPos hcharPos
  have hvNeg_tan : (vNeg : TangentSpace (Manifold.unitTorusModel (Fin 2)) x) ≠ 0 := hvNeg_ne
  have hvPos_tan : (vPos : TangentSpace (Manifold.unitTorusModel (Fin 2)) x) ≠ 0 := hvPos_ne
  have hmf_pow : ∀ (n : ℕ) (w : Fin 2 → ℝ),
      (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) (f^[n]) x) w =
        ((A ^ n).map (Int.castRingHom ℝ)) *ᵥ w := by
    intro n w
    change (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
      ((_root_.UnitAddTorus.matrixEndomorphism A)^[n]) x) w = _
    rw [_root_.UnitAddTorus.matrixEndomorphism_iterate,
      UnitAddTorus.mfderiv_matrixEndomorphism_fin_two]
    rfl
  refine ⟨vNeg, vPos, Real.log |lamNeg|, Real.log |lamPos|, hvNeg_tan, hvPos_tan,
    Real.log_neg (abs_pos.mpr hlamNeg_ne) hlamNeg_lt, Real.log_pos hlamPos_gt,
    Eventually.of_forall fun n ↦ ?_,
    tendsto_eigenvector_lyapunov x hlamNeg_ne hvNeg_ne heig_neg_one,
    tendsto_eigenvector_lyapunov x hlamPos_ne hvPos_ne heig_pos_one⟩
  constructor
  · intro h0
    rw [hmf_pow n vNeg, mulVec_map_pow_eigenvector A lamNeg vNeg heig_neg_one n] at h0
    rcases smul_eq_zero.mp h0 with hlam | hv0
    · exact pow_ne_zero n hlamNeg_ne hlam
    · exact hvNeg_ne hv0
  · intro h0
    rw [hmf_pow n vPos, mulVec_map_pow_eigenvector A lamPos vPos heig_pos_one n] at h0
    rcases smul_eq_zero.mp h0 with hlam | hv0
    · exact pow_ne_zero n hlamPos_ne hlam
    · exact hvPos_ne hv0

/-- The identity map `id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` satisfies
`torusFiberExpansionRate id ≤ 0`, and hence fails `HasPositiveToralExpansion id`. -/
theorem not_hasPositiveToralExpansion_id_unitAddTorus :
    ¬ HasPositiveToralExpansion
      (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) := by
  rw [hasPositiveToralExpansion_iff, not_lt, torusFiberExpansionRate_def]
  let e1 : Fin 2 → ℝ := ![1, 0]
  let e1T : ∀ y : UnitAddTorus (Fin 2), TangentSpace (Manifold.unitTorusModel (Fin 2)) y :=
    fun _ ↦ e1
  have he1_tan : ∀ y : UnitAddTorus (Fin 2),
      @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _ (e1T y) = 1 := by
    intro y
    change @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _ e1 = 1
    rw [norm_tangentSpace_unitAddTorus]
    simp [e1]
  have hstep_e1 : ∀ (n : ℕ) (x : UnitAddTorus (Fin 2)),
      torusFiberExpansionStep
        (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) n x (e1T x) = 0 := by
    intro n x
    rw [torusFiberExpansionStep_def, Function.iterate_id]
    have hinv : ∀ y : UnitAddTorus (Fin 2),
        @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _
          ((tangentInvMap (Manifold.unitTorusModel (Fin 2))
            (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) y) (e1T x)) = 1 := by
      intro y
      have hbij : Function.Bijective
          (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) y) := by
        rw [mfderiv_id]
        exact Function.bijective_id
      have happ := tangentInvMap_apply_mfderiv (Manifold.unitTorusModel (Fin 2)) hbij (e1T y)
      rw [mfderiv_id] at happ
      change (tangentInvMap (Manifold.unitTorusModel (Fin 2))
        (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) y) (e1T x) = e1T y at happ
      exact (congrArg (@norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _) happ).trans
        (he1_tan y)
    simp [hinv]
  let S : Set ℝ := {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∀ (x : UnitAddTorus (Fin 2))
    (v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x),
    ‖v‖ = 1 → (n : ℝ) * r ≤ torusFiberExpansionStep
      (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) n x v}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨1, le_rfl, fun x v hv ↦ ?_⟩
    rw [torusFiberExpansionStep_def, Function.iterate_id]
    have hinv : ∀ y : UnitAddTorus (Fin 2),
        @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _
          ((tangentInvMap (Manifold.unitTorusModel (Fin 2))
            (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) y) v) = 1 := by
      intro y
      have hbij : Function.Bijective
          (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) y) := by
        rw [mfderiv_id]
        exact Function.bijective_id
      let v_pi : Fin 2 → ℝ := v
      let v_y : TangentSpace (Manifold.unitTorusModel (Fin 2)) y := v_pi
      have happ := tangentInvMap_apply_mfderiv (Manifold.unitTorusModel (Fin 2)) hbij v_y
      rw [mfderiv_id] at happ
      change (tangentInvMap (Manifold.unitTorusModel (Fin 2))
        (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) y) v = v_y at happ
      rw [happ]
      change @norm (TangentSpace (Manifold.unitTorusModel (Fin 2)) y) _ v_pi = 1
      rw [norm_tangentSpace_unitAddTorus y v_pi, ← norm_tangentSpace_unitAddTorus x v_pi]
      exact hv
    simp [hinv]
  refine csSup_le ⟨0, h0_mem⟩ ?_
  rintro r ⟨n, hn, hr⟩
  have hle := hr (0 : UnitAddTorus (Fin 2)) (e1T 0) (he1_tan 0)
  rw [hstep_e1 n (0 : UnitAddTorus (Fin 2))] at hle
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- The identity map `id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` is not non-uniformly
hyperbolic with respect to normalized Haar `volume`. -/
theorem not_isManifoldNonUniformlyHyperbolic_id_unitAddTorus :
    ¬ IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2))
      (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  rintro ⟨_, hae⟩
  obtain ⟨x, _, vPos, _, cPos, _, hvPos, _, hcPos, _, _, htend⟩ := hae.exists
  have hnorm_eq : ∀ n : ℕ,
      ‖(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
        ((id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))^[n]) x) vPos‖ = ‖vPos‖ := by
    intro n
    rw [Function.iterate_id, mfderiv_id, ContinuousLinearMap.id_apply]
  simp only [hnorm_eq] at htend
  have hzero : Tendsto (fun n : ℕ ↦ Real.log ‖vPos‖ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  linarith [tendsto_nhds_unique htend hzero]

example :
    IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2))
      (_root_.UnitAddTorus.matrixEndomorphism (Matrix.of ![![(3 : ℤ), 1], ![1, 1]]))
      (volume : Measure (_root_.UnitAddTorus (Fin 2))) :=
  isManifoldNonUniformlyHyperbolic_matrixEndomorphism (by decide) (by decide)

end Dynamics

end PaperLib
