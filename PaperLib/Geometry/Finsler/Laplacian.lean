module

public import PaperLib.Geometry.Finsler.DualCalculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The Euclidean Finsler Laplacian, Chain Rule, and Radial Formulas

Develops the divergence-form Euclidean Finsler Laplacian
`Δ_M u(x) = div(M(∇u) ∇M(∇u))(x) = tr(D(y ↦ ℒ_M(∇u(y)))_x)` on `EuclideanSpace ℝ (Fin n)`
for $C^2$ strictly convex Minkowski norms `M`, including Euclidean specialization, scaling and
translation invariance, the flux-differentiable chain rule, the Ferone--Kawohl / Cianchi--Salani
radial formula on `ℝⁿ \ {0}`, and the global radial-squared formula everywhere on `ℝⁿ` (including
the origin).

## Main declarations

- **Divergence & Finsler Laplacian**: `euclideanDiv`, `euclideanDiv_def`, `euclideanDiv_apply`,
  `euclideanDiv_eq_sum_inner`, `euclideanDiv_smul`, `euclideanDiv_id`,
  `euclideanDiv_const_smul`, `euclideanDiv_add`, `euclideanDiv_comp_add_right`,
  `finslerLaplacian`, `finslerLaplacian_def`, `finslerLaplacian_apply`,
  `finslerLaplacian_eq_euclideanDiv_smul_gradient`, `finslerLaplacian_congr_of_eventuallyEq`,
  `finslerLaplacian_const`, `finslerLaplacian_norm_eq_laplacian`.
- **Invariances & Chain Rule**: `IsC2MinkowskiNorm.finslerLaplacian_const_mul_nonneg`,
  `IsC2MinkowskiNorm.finslerLaplacian_const_mul`, `finslerLaplacian_comp_add_right`,
  `gradient_comp_scalar`, `IsC2MinkowskiNorm.differentiableAt_legendreMap_gradient_comp`,
  `IsC2MinkowskiNorm.finslerLaplacian_comp`,
  `IsC2MinkowskiNorm.differentiableAt_legendreMap_gradient`,
  `IsC2MinkowskiNorm.finslerLaplacian_comp_of_ne_zero`.
- **Radial & Radial-Squared Formulas**: `IsC2MinkowskiNorm.finslerLaplacian_comp_dualNorm`,
  `IsC2MinkowskiNorm.legendreMap_gradient_comp_sq_dualNorm`,
  `IsC2MinkowskiNorm.differentiableAt_legendreMap_gradient_comp_sq_dualNorm`,
  `IsC2MinkowskiNorm.finslerLaplacian_comp_sq_dualNorm`.
- **Witnesses**: `IsC2MinkowskiNorm.finslerLaplacian_sq_dualNorm`,
  `IsC2MinkowskiNorm.finslerLaplacian_pow_four_dualNorm`, `finslerLaplacian_sq_dualNorm_ell4Norm2`,
  `laplacian_norm_sq_eq`.

## References

* Nicola Garofalo, Paolo Salani, *Positive solutions of a critical equation in sub-Finsler
  geometry*, arXiv:2401.09319 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

/-! ### 1. Euclidean Divergence and Basic Calculus Rules -/

section EuclideanDiv

variable {n : ℕ}

/-- The Euclidean divergence `div(X)(x) = tr(DX_x)` of a vector field
`X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`. -/
noncomputable def euclideanDiv
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ X x).toLinearMap

/-- Definitional formula for `FinslerGeometry.euclideanDiv`. -/
theorem euclideanDiv_def
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv X x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ X x).toLinearMap := rfl

/-- Pointwise evaluation of `FinslerGeometry.euclideanDiv`. -/
@[grind =]
theorem euclideanDiv_apply
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv X x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ X x).toLinearMap := rfl

/-- Divergence computed in any orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanDiv_eq_sum_inner {ι : Type*} [Fintype ι]
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanDiv X x = ∑ i : ι, ⟪b i, fderiv ℝ X x (b i)⟫ := by
  rw [euclideanDiv_def, LinearMap.trace_eq_sum_inner _ b]
  rfl

/-- Divergence is determined by the germ of `X` in a neighborhood of `x`. -/
theorem euclideanDiv_congr_of_eventuallyEq
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : X =ᶠ[𝓝 x] Y) :
    euclideanDiv X x = euclideanDiv Y x := by
  rw [euclideanDiv_def, euclideanDiv_def, h.fderiv_eq]

/-- Divergence of a constant vector field is `0`. -/
@[simp]
theorem euclideanDiv_const (c x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv (fun _ ↦ c) x = 0 := by
  rw [euclideanDiv_def, fderiv_const_apply]; simp

/-- Divergence of the identity vector field `y ↦ y` is the dimension `n`. -/
@[simp]
theorem euclideanDiv_id (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv (fun y : EuclideanSpace ℝ (Fin n) ↦ y) x = (n : ℝ) := by
  rw [euclideanDiv_def, fderiv_fun_id]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) LinearMap.id = (n : ℝ)
  rw [LinearMap.trace_id, finrank_euclideanSpace_fin]

/-- Divergence of a constant-scaled vector field. -/
theorem euclideanDiv_const_smul (c : ℝ)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv (fun y ↦ c • X y) x = c * euclideanDiv X x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  have h : (fderiv ℝ (fun y ↦ c • X y) x).toLinearMap = c • (fderiv ℝ X x).toLinearMap := by
    change (fderiv ℝ (c • X) x).toLinearMap = c • (fderiv ℝ X x).toLinearMap
    rw [fderiv_const_smul_field]
    rfl
  rw [h, map_smul, smul_eq_mul]

/-- Additivity of Euclidean divergence for differentiable vector fields. -/
theorem euclideanDiv_add {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    euclideanDiv (fun y ↦ X y + Y y) x = euclideanDiv X x + euclideanDiv Y x := by
  rw [euclideanDiv_def, euclideanDiv_def, euclideanDiv_def, fderiv_fun_add hX hY,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- **Product Rule for Euclidean Divergence.** For a scalar function `φ` and vector field `X`
differentiable at `x`, `div(φ • X)(x) = φ(x) div(X)(x) + ⟪∇φ(x), X(x)⟫`. -/
theorem euclideanDiv_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) (hX : DifferentiableAt ℝ X x) :
    euclideanDiv (fun y ↦ φ y • X y) x = φ x * euclideanDiv X x + ⟪gradient φ x, X x⟫ := by
  have hprod : HasFDerivAt (fun y ↦ φ y • X y)
      (φ x • fderiv ℝ X x + (fderiv ℝ φ x).smulRight (X x)) x :=
    hφ.hasFDerivAt.smul hX.hasFDerivAt
  rw [euclideanDiv_def, euclideanDiv_def, hprod.fderiv, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
  congr 1
  have hrank : ((fderiv ℝ φ x).smulRight (X x)).toLinearMap =
      (InnerProductSpace.rankOne ℝ (X x) (gradient φ x)).toLinearMap := by
    apply LinearMap.ext; intro v
    change fderiv ℝ φ x v • X x = ⟪gradient φ x, v⟫ • X x
    simp [gradient]
  rw [hrank, InnerProductSpace.trace_rankOne]

/-- Translation invariance of Euclidean divergence: `div(y ↦ X (y + a))(x) = div(X)(x + a)`. -/
theorem euclideanDiv_comp_add_right
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv (fun y ↦ X (y + a)) x = euclideanDiv X (x + a) := by
  rw [euclideanDiv_def, euclideanDiv_def, fderiv_comp_add_right]

end EuclideanDiv

/-! ### 2. The Euclidean Finsler Laplacian -/

section FinslerLaplacianDef

variable {n : ℕ}

/-- The **Euclidean Finsler Laplacian** of `u : ℝⁿ → ℝ` with respect to a Minkowski norm `M`:
`Δ_M u(x) = div(y ↦ ℒ_M(∇u(y)))(x)`. For any $C^2$ strictly convex Minkowski norm `M`,
`ℒ_M(ξ) = M(ξ) ∇M(ξ)` everywhere (including `ξ = 0`), matching `div(M(∇u) ∇M(∇u))`. -/
noncomputable def finslerLaplacian
    (M : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  euclideanDiv (fun y ↦ legendreMap M (gradient u y)) x

/-- Definitional formula for `FinslerGeometry.finslerLaplacian`. -/
theorem finslerLaplacian_def (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M u x = euclideanDiv (fun y ↦ legendreMap M (gradient u y)) x := rfl

/-- Pointwise evaluation of `FinslerGeometry.finslerLaplacian`. -/
@[grind =]
theorem finslerLaplacian_apply (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M u x = euclideanDiv (fun y ↦ legendreMap M (gradient u y)) x := rfl

/-- Equivalence with the explicit `div(M(∇u) ∇M(∇u))` form for every $C^2$ strictly convex
Minkowski norm `M`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_eq_euclideanDiv_smul_gradient
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM : IsC2MinkowskiNorm M)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M u x =
      euclideanDiv (fun y ↦ M (gradient u y) • gradient M (gradient u y)) x := by
  rw [finslerLaplacian_def]
  congr 1; funext y
  exact hM.legendreMap_eq_smul_gradient (gradient u y)

/-- The Finsler Laplacian is local: if `u = v` near `x`, then `Δ_M u(x) = Δ_M v(x)`. -/
theorem finslerLaplacian_congr_of_eventuallyEq (M : EuclideanSpace ℝ (Fin n) → ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) :
    finslerLaplacian M u x = finslerLaplacian M v x := by
  rw [finslerLaplacian_def, finslerLaplacian_def]
  refine euclideanDiv_congr_of_eventuallyEq ?_
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [gradient, gradient, hy.fderiv_eq]

/-- The Finsler Laplacian of a constant function vanishes everywhere. -/
@[simp]
theorem finslerLaplacian_const (M : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : finslerLaplacian M (fun _ ↦ c) x = 0 := by
  rw [finslerLaplacian_def]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ legendreMap M (gradient (fun _ ↦ c) y)) =
      fun _ ↦ legendreMap M 0 := funext fun y ↦ by simp [gradient]
  rw [heq, euclideanDiv_const]

/-- For the Euclidean norm `y ↦ ‖y‖`, `legendreMap` is the identity. -/
theorem legendreMap_norm (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y = y := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_legendreMap,
    show halfSq (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) = (1 / 2 : ℝ) • fun z ↦ ‖z‖ ^ 2 from
      funext fun _ ↦ by simp [halfSq_apply],
    fderiv_const_smul_field, fderiv_norm_sq]
  simp [smul_eq_mul]

/-- **Euclidean Specialization.** For `M(y) = ‖y‖`, the Finsler Laplacian coincides with Mathlib's
Euclidean Laplacian `Laplacian.laplacian u x`. -/
theorem finslerLaplacian_norm_eq_laplacian (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) u x = Laplacian.laplacian u x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [finslerLaplacian_def, show (fun y ↦ legendreMap (fun z ↦ ‖z‖) (gradient u y)) = gradient u
    from funext fun y ↦ legendreMap_norm (gradient u y),
    euclideanDiv_eq_sum_inner _ x b,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
  let D : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad_eq : gradient u = D ∘ fderiv ℝ u := rfl
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ u) x
  · have hfd : fderiv ℝ (gradient u) x = D.comp (fderiv ℝ (fderiv ℝ u) x) := by
      rw [hgrad_eq]; exact (D.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, real_inner_comm]
    change ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fderiv ℝ u) x (b i)), b i⟫ = _
    rw [InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]
    rfl
  · have hnd : ¬ DifferentiableAt ℝ (gradient u) x := fun hdg ↦ by
      have hinv : fderiv ℝ u =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap ∘
            gradient u := by
        funext y; simp [gradient]
      exact hd (hinv ▸ (InnerProductSpace.toDual ℝ _).toContinuousLinearMap.differentiableAt.comp
        x hdg)
    rw [fderiv_zero_of_not_differentiableAt hnd, zero_apply, inner_zero_right,
      iteratedFDeriv_two_apply, fderiv_zero_of_not_differentiableAt hd]
    simp

/-- Translation invariance of the Finsler Laplacian: `Δ_M(y ↦ u (y + a))(x) = Δ_M u (x + a)`. -/
theorem finslerLaplacian_comp_add_right (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (a x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M (fun y ↦ u (y + a)) x = finslerLaplacian M u (x + a) := by
  rw [finslerLaplacian_def, finslerLaplacian_def]
  have hflux : (fun y ↦ legendreMap M (gradient (fun z ↦ u (z + a)) y)) =
      fun y ↦ legendreMap M (gradient u (y + a)) := funext fun y ↦ by
    simp [gradient, fderiv_comp_add_right]
  rw [hflux]
  exact euclideanDiv_comp_add_right (fun y ↦ legendreMap M (gradient u y)) a x

/-- Positive `1`-homogeneity of the Finsler Laplacian for $C^2$ strictly convex Minkowski norms:
`Δ_M(c * u) = c * Δ_M(u)` for `c ≥ 0`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_const_mul_nonneg {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsC2MinkowskiNorm M) {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M (fun y ↦ c * u y) x = c * finslerLaplacian M u x := by
  rw [finslerLaplacian_def, finslerLaplacian_def]
  have hgrad : ∀ y, gradient (fun z ↦ c * u z) y = c • gradient u y := fun y ↦ by
    change gradient (c • u) y = c • gradient u y
    rw [gradient, gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  have hflux : (fun y ↦ legendreMap M (gradient (fun z ↦ c * u z) y)) =
      fun y ↦ c • legendreMap M (gradient u y) := funext fun y ↦ by
    rw [hgrad y, hM.legendreMap_smul_nonneg hc]
  rw [hflux, euclideanDiv_const_smul]

/-- Full-real `1`-homogeneity of the Finsler Laplacian for reversible $C^2$ strictly convex
Minkowski norms: `Δ_M(c * u) = c * Δ_M(u)` for **every** real scalar `c : ℝ`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_const_mul {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M (fun y ↦ c * u y) x = c * finslerLaplacian M u x := by
  rw [finslerLaplacian_def, finslerLaplacian_def]
  have hgrad : ∀ y, gradient (fun z ↦ c * u z) y = c • gradient u y := fun y ↦ by
    change gradient (c • u) y = c • gradient u y
    rw [gradient, gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  have hflux : (fun y ↦ legendreMap M (gradient (fun z ↦ c * u z) y)) =
      fun y ↦ c • legendreMap M (gradient u y) := funext fun y ↦ by
    rw [hgrad y, hM.legendreMap_smul hrev]
  rw [hflux, euclideanDiv_const_smul]

end FinslerLaplacianDef

/-! ### 3. Chain Rule for the Finsler Laplacian -/

section ChainRule

variable {n : ℕ}

private lemma differentiableAt_deriv_of_contDiffAt_two {F : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F t) : DifferentiableAt ℝ (deriv F) t := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ F) t :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv : deriv F = fun s ↦ fderiv ℝ F s 1 := funext fun _ ↦ rfl
  rw [hderiv]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hf1

/-- Gradient chain rule for scalar post-composition `F ∘ u`. -/
theorem gradient_comp_scalar {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F (u x))
    (hu : DifferentiableAt ℝ u x) :
    gradient (F ∘ u) x = deriv F (u x) • gradient u x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hfd : HasFDerivAt (F ∘ u) (deriv F (u x) • fderiv ℝ u x) x :=
    hF.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, smul_apply, smul_eq_mul,
    real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]

/-- Flux-field differentiability for `F ∘ u` when `F` is `C^2` at `u x`, `u` is differentiable on a
neighborhood of `x`, and the flux field `y ↦ ℒ_M(∇u(y))` is differentiable at `x`. -/
theorem IsC2MinkowskiNorm.differentiableAt_legendreMap_gradient_comp
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M)
    {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F (u x)) (hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hflux : DifferentiableAt ℝ (fun y ↦ legendreMap M (gradient u y)) x) :
    DifferentiableAt ℝ (fun y ↦ legendreMap M (gradient (F ∘ u) y)) x := by
  have hF_ev : ∀ᶠ t in 𝓝 (u x), DifferentiableAt ℝ F t :=
    (hF.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hu_cont : ContinuousAt u x := hu_ev.self_of_nhds.continuousAt
  have hev : (fun y ↦ legendreMap M (gradient (F ∘ u) y)) =ᶠ[𝓝 x]
      fun y ↦ deriv F (u y) • legendreMap M (gradient u y) := by
    filter_upwards [hu_ev, hu_cont.eventually hF_ev] with y hy hFy
    rw [gradient_comp_scalar hFy hy, hM.legendreMap_smul hrev]
  have hF'_diff : DifferentiableAt ℝ (deriv F) (u x) :=
    differentiableAt_deriv_of_contDiffAt_two hF
  have hcomp_diff : DifferentiableAt ℝ (fun y ↦ deriv F (u y)) x :=
    hF'_diff.comp x hu_ev.self_of_nhds
  exact (hcomp_diff.smul hflux).congr_of_eventuallyEq hev

/-- **Chain Rule for the Finsler Laplacian (Flux-Differentiable Form).** If `M` is a reversible
$C^2$ strictly convex Minkowski norm, `F` is `C^2` at `u x`, `u` is differentiable near `x`, and
the Finsler flux field `y ↦ ℒ_M(∇u(y))` is differentiable at `x`, then
`Δ_M(F ∘ u)(x) = F'(u(x)) Δ_M(u)(x) + F''(u(x)) M(∇u(x))²`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_comp {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M)
    {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F (u x)) (hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hflux : DifferentiableAt ℝ (fun y ↦ legendreMap M (gradient u y)) x) :
    finslerLaplacian M (F ∘ u) x =
      deriv F (u x) * finslerLaplacian M u x +
        deriv (deriv F) (u x) * M (gradient u x) ^ 2 := by
  have hF_ev : ∀ᶠ t in 𝓝 (u x), DifferentiableAt ℝ F t :=
    (hF.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hu_cont : ContinuousAt u x := hu_ev.self_of_nhds.continuousAt
  have hev : (fun y ↦ legendreMap M (gradient (F ∘ u) y)) =ᶠ[𝓝 x]
      fun y ↦ deriv F (u y) • legendreMap M (gradient u y) := by
    filter_upwards [hu_ev, hu_cont.eventually hF_ev] with y hy hFy
    rw [gradient_comp_scalar hFy hy, hM.legendreMap_smul hrev]
  have hF'_diff : DifferentiableAt ℝ (deriv F) (u x) :=
    differentiableAt_deriv_of_contDiffAt_two hF
  have hcomp_diff : DifferentiableAt ℝ (fun y ↦ deriv F (u y)) x :=
    hF'_diff.comp x hu_ev.self_of_nhds
  rw [finslerLaplacian_def, euclideanDiv_congr_of_eventuallyEq hev,
    euclideanDiv_smul hcomp_diff hflux, ← finslerLaplacian_def]
  congr 1
  have hgrad : gradient (fun y ↦ deriv F (u y)) x = deriv (deriv F) (u x) • gradient u x :=
    gradient_comp_scalar hF'_diff hu_ev.self_of_nhds
  rw [hgrad, real_inner_smul_left, real_inner_comm, hM.inner_legendreMap_self]

/-- **Flux Differentiability Away from Critical Points.** If `u` is `C^2` at `x` and `∇u(x) ≠ 0`,
then the Finsler flux field `y ↦ ℒ_M(∇u(y))` is differentiable at `x`. -/
theorem IsC2MinkowskiNorm.differentiableAt_legendreMap_gradient
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM : IsC2MinkowskiNorm M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hgrad : gradient u x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ legendreMap M (gradient u y)) x := by
  let D : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hL : DifferentiableAt ℝ (legendreMap M) (gradient u x) := by
    have hcd := ((hM.contDiffAt_halfSq hgrad).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
    exact D.differentiableAt.comp (gradient u x) hcd
  have hgu : DifferentiableAt ℝ (gradient u) x :=
    D.differentiableAt.comp x ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  exact hL.comp x hgu

/-- **Chain Rule Away from Critical Points.** If `u` is `C^2` at `x`, `∇u(x) ≠ 0`, and `F` is `C^2`
at `u x`, then `Δ_M(F ∘ u)(x) = F'(u(x)) Δ_M(u)(x) + F''(u(x)) M(∇u(x))²`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_comp_of_ne_zero {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M)
    {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F (u x)) (hu : ContDiffAt ℝ 2 u x) (hgrad : gradient u x ≠ 0) :
    finslerLaplacian M (F ∘ u) x =
      deriv F (u x) * finslerLaplacian M u x +
        deriv (deriv F) (u x) * M (gradient u x) ^ 2 :=
  hM.finslerLaplacian_comp hrev hF
    ((hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
    (hM.differentiableAt_legendreMap_gradient hu hgrad)

end ChainRule

/-! ### 4. Radial and Radial-Squared Formulas for the Finsler Laplacian -/

section RadialFormulas

variable {n : ℕ}

/-- **Ferone--Kawohl / Cianchi--Salani Radial Formula.** Let `M` be a reversible $C^2$ strictly
convex Minkowski norm on `ℝⁿ`, and let `k : ℝ → ℝ` be `C^2` at `M^0(x)` with `x ≠ 0`. Then
`Δ_M(k ∘ M^0)(x) = k''(M^0(x)) + ((n - 1) / M^0(x)) k'(M^0(x))`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_comp_dualNorm {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M)
    {k : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hk : ContDiffAt ℝ 2 k (dualNorm M x)) :
    finslerLaplacian M (k ∘ dualNorm M) x =
      deriv (deriv k) (dualNorm M x) +
        ((n : ℝ) - 1) / dualNorm M x * deriv k (dualNorm M x) := by
  have hk_ev : ∀ᶠ t in 𝓝 (dualNorm M x), DifferentiableAt ℝ k t :=
    (hk.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
  have hflux_ev : (fun y ↦ legendreMap M (gradient (k ∘ dualNorm M) y)) =ᶠ[𝓝 x]
      fun y ↦ (deriv k (dualNorm M y) / dualNorm M y) • y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx,
      hM.continuous_dualNorm.continuousAt.eventually hk_ev] with y hy hky
    have hd_y : DifferentiableAt ℝ (dualNorm M) y := (hM.hasFDerivAt_dualNorm hy).differentiableAt
    rw [gradient_comp_scalar hky hd_y, hM.legendreMap_smul hrev, hM.gradient_dualNorm hy,
      hM.legendreMap_pos_smul (inv_pos.mpr (hM.dualNorm_pos_of_ne_zero hy)),
      hM.legendreMap_legendreInv, smul_smul, div_eq_mul_inv]
  have hpos : 0 < dualNorm M x := hM.dualNorm_pos_of_ne_zero hx
  have hk'_diff : DifferentiableAt ℝ (deriv k) (dualNorm M x) :=
    differentiableAt_deriv_of_contDiffAt_two hk
  have hq_deriv : HasDerivAt (fun t : ℝ ↦ deriv k t / t)
      ((deriv (deriv k) (dualNorm M x) * dualNorm M x - deriv k (dualNorm M x)) /
        dualNorm M x ^ 2) (dualNorm M x) := by
    have h1 := hk'_diff.hasDerivAt.div (hasDerivAt_id (dualNorm M x)) hpos.ne'
    exact h1.congr_deriv (by simp)
  have hφ_diff : DifferentiableAt ℝ (fun y ↦ deriv k (dualNorm M y) / dualNorm M y) x :=
    (hq_deriv.comp_hasFDerivAt x (hM.hasFDerivAt_dualNorm hx)).differentiableAt
  have hφ_grad : gradient (fun y ↦ deriv k (dualNorm M y) / dualNorm M y) x =
      ((deriv (deriv k) (dualNorm M x) * dualNorm M x - deriv k (dualNorm M x)) /
        dualNorm M x ^ 2) • gradient (dualNorm M) x := by
    have h1 := gradient_comp_scalar hq_deriv.differentiableAt
      (hM.hasFDerivAt_dualNorm hx).differentiableAt
    rwa [hq_deriv.deriv] at h1
  have hid : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y) x := differentiableAt_id
  rw [finslerLaplacian_def, euclideanDiv_congr_of_eventuallyEq hflux_ev,
    euclideanDiv_smul hφ_diff hid, euclideanDiv_id, hφ_grad,
    real_inner_smul_left, hM.inner_gradient_dualNorm_self]
  field_simp [hpos.ne']
  ring

/-- **Global Radial-Squared Flux Identity.** For any reversible $C^2$ strictly convex Minkowski
norm `M` and `g : ℝ → ℝ` differentiable at `M^0(y)²`, the flux field of `g ∘ (M^0)²` equals
`2 g'(M^0(y)²) y` everywhere on `ℝⁿ` (including `y = 0`). -/
theorem IsC2MinkowskiNorm.legendreMap_gradient_comp_sq_dualNorm
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M)
    {g : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (dualNorm M y ^ 2)) :
    legendreMap M (gradient (fun z ↦ g (dualNorm M z ^ 2)) y) =
      (2 * deriv g (dualNorm M y ^ 2)) • y := by
  have hgrad : gradient (fun z ↦ g (dualNorm M z ^ 2)) y =
      deriv g (dualNorm M y ^ 2) • gradient (fun z ↦ dualNorm M z ^ 2) y :=
    gradient_comp_scalar hg (hM.hasFDerivAt_sq_dualNorm y).differentiableAt
  rw [hgrad, hM.gradient_sq_dualNorm, smul_smul, hM.legendreMap_smul hrev,
    hM.legendreMap_legendreInv, mul_comm]

/-- **Global Flux Differentiability for Radial-Squared Functions.** If `g : ℝ → ℝ` is `C^2` at
`M^0(x)²`, then the flux field `y ↦ ℒ_M(∇(g ∘ (M^0)²)(y))` is differentiable at every `x : ℝⁿ`
(including `x = 0`). -/
theorem IsC2MinkowskiNorm.differentiableAt_legendreMap_gradient_comp_sq_dualNorm
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M)
    {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (dualNorm M x ^ 2)) :
    DifferentiableAt ℝ (fun y ↦ legendreMap M (gradient (fun z ↦ g (dualNorm M z ^ 2)) y)) x := by
  have hg_ev : ∀ᶠ t in 𝓝 (dualNorm M x ^ 2), DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
  have hev : (fun y ↦ legendreMap M (gradient (fun z ↦ g (dualNorm M z ^ 2)) y)) =ᶠ[𝓝 x]
      fun y ↦ (2 * deriv g (dualNorm M y ^ 2)) • y := by
    filter_upwards [hM.contDiff_sq_dualNorm.continuous.continuousAt.eventually hg_ev] with y hy
    exact hM.legendreMap_gradient_comp_sq_dualNorm hrev hy
  have hg'_diff : DifferentiableAt ℝ (deriv g) (dualNorm M x ^ 2) :=
    differentiableAt_deriv_of_contDiffAt_two hg
  have hφ : DifferentiableAt ℝ (fun y ↦ 2 * deriv g (dualNorm M y ^ 2)) x :=
    (DifferentiableAt.comp (g := deriv g) x hg'_diff
      (hM.hasFDerivAt_sq_dualNorm x).differentiableAt).const_mul (2 : ℝ)
  exact (hφ.smul differentiableAt_id).congr_of_eventuallyEq hev

/-- **Global Radial-Squared Finsler Laplacian Formula.** For any reversible $C^2$ strictly convex
Minkowski norm `M` and `g : ℝ → ℝ` of class `C^2` at `M^0(x)²`, at **every** point `x : ℝⁿ`
(including `x = 0`):
`Δ_M(g ∘ (M^0)²)(x) = 4 M^0(x)² g''(M^0(x)²) + 2 n g'(M^0(x)²)`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_comp_sq_dualNorm
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M)
    {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (dualNorm M x ^ 2)) :
    finslerLaplacian M (fun z ↦ g (dualNorm M z ^ 2)) x =
      4 * dualNorm M x ^ 2 * deriv (deriv g) (dualNorm M x ^ 2) +
        2 * (n : ℝ) * deriv g (dualNorm M x ^ 2) := by
  have hg_ev : ∀ᶠ t in 𝓝 (dualNorm M x ^ 2), DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by simp)
  have hev : (fun y ↦ legendreMap M (gradient (fun z ↦ g (dualNorm M z ^ 2)) y)) =ᶠ[𝓝 x]
      fun y ↦ (2 * deriv g (dualNorm M y ^ 2)) • y := by
    filter_upwards [hM.contDiff_sq_dualNorm.continuous.continuousAt.eventually hg_ev] with y hy
    exact hM.legendreMap_gradient_comp_sq_dualNorm hrev hy
  have hg'_diff : DifferentiableAt ℝ (deriv g) (dualNorm M x ^ 2) :=
    differentiableAt_deriv_of_contDiffAt_two hg
  have h2g' : HasDerivAt (fun t ↦ 2 * deriv g t) (2 * deriv (deriv g) (dualNorm M x ^ 2))
      (dualNorm M x ^ 2) := hg'_diff.hasDerivAt.const_mul (2 : ℝ)
  have hφ : DifferentiableAt ℝ (fun y ↦ 2 * deriv g (dualNorm M y ^ 2)) x :=
    (DifferentiableAt.comp (g := deriv g) x hg'_diff
      (hM.hasFDerivAt_sq_dualNorm x).differentiableAt).const_mul (2 : ℝ)
  have hφ_grad : gradient (fun y ↦ 2 * deriv g (dualNorm M y ^ 2)) x =
      (2 * deriv (deriv g) (dualNorm M x ^ 2)) • gradient (fun z ↦ dualNorm M z ^ 2) x := by
    have h1 := gradient_comp_scalar h2g'.differentiableAt
      (hM.hasFDerivAt_sq_dualNorm x).differentiableAt
    rwa [h2g'.deriv] at h1
  have hid : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y) x := differentiableAt_id
  rw [finslerLaplacian_def, euclideanDiv_congr_of_eventuallyEq hev,
    euclideanDiv_smul hφ hid, euclideanDiv_id, hφ_grad,
    hM.gradient_sq_dualNorm, smul_smul, real_inner_smul_left, real_inner_comm,
    hM.inner_legendreInv_self]
  ring

end RadialFormulas

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

variable {n : ℕ}

/-- For any reversible $C^2$ strictly convex Minkowski norm `M` on `ℝⁿ`,
`Δ_M((M^0)²) = 2 n` identically on `ℝⁿ`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_sq_dualNorm {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M) (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M (fun z ↦ dualNorm M z ^ 2) x = 2 * (n : ℝ) := by
  have h := hM.finslerLaplacian_comp_sq_dualNorm hrev (g := fun t : ℝ ↦ t) (x := x)
    contDiffAt_id
  have hd1 : deriv (fun t : ℝ ↦ t) = fun _ ↦ (1 : ℝ) := funext fun t ↦ (hasDerivAt_id t).deriv
  rw [hd1, deriv_const] at h
  simpa using h

/-- For any reversible $C^2$ strictly convex Minkowski norm `M` on `ℝⁿ`,
`Δ_M((M^0)⁴)(x) = (4 n + 8) M^0(x)²` everywhere on `ℝⁿ`. -/
theorem IsC2MinkowskiNorm.finslerLaplacian_pow_four_dualNorm {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : IsC2MinkowskiNorm M) (hrev : IsReversible M) (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian M (fun z ↦ dualNorm M z ^ 4) x = (4 * (n : ℝ) + 8) * dualNorm M x ^ 2 := by
  have heq : (fun z ↦ dualNorm M z ^ 4) = fun z ↦ (dualNorm M z ^ 2) ^ 2 :=
    funext fun z ↦ by ring
  rw [heq]
  have h := hM.finslerLaplacian_comp_sq_dualNorm hrev (g := fun t : ℝ ↦ t ^ 2) (x := x)
    (contDiffAt_id.pow 2)
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t :=
    funext fun t ↦ by simp
  have hd2 : deriv (fun t : ℝ ↦ 2 * t) (dualNorm M x ^ 2) = 2 := by
    simp
  rw [hd1, hd2] at h
  linarith

/-- Non-Euclidean witness: `Δ_{ell4Norm2}((ell4Norm2^0)²) = 4` everywhere on `ℝ²`. -/
theorem finslerLaplacian_sq_dualNorm_ell4Norm2 (x : EuclideanSpace ℝ (Fin 2)) :
    finslerLaplacian ell4Norm2 (fun z ↦ dualNorm ell4Norm2 z ^ 2) x = 4 := by
  rw [isC2MinkowskiNorm_ell4Norm2.finslerLaplacian_sq_dualNorm isReversible_ell4Norm2 x]
  norm_num

/-- Euclidean consistency check: `Laplacian.laplacian (fun z ↦ ‖z‖²) x = 2 n`. -/
theorem laplacian_norm_sq_eq (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) x = 2 * (n : ℝ) := by
  rw [← finslerLaplacian_norm_eq_laplacian]
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) =
      fun z ↦ dualNorm (fun y ↦ ‖y‖) z ^ 2 := funext fun z ↦ by rw [dualNorm_norm]
  rw [heq]
  exact isC2MinkowskiNorm_norm.finslerLaplacian_sq_dualNorm isReversible_norm x

end Witnesses

end FinslerGeometry
