/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.LinearizedConvection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Conservative-Form Convection, Complexified Linearization, and Normal-Mode Stability

General $d$-dimensional conservative-form Navier–Stokes convection `div (u ⊗ v)`, quadratic
perturbation expansion, box integration-by-parts decomposition and non-self-adjointness,
complexified spatial differential operators on `EuclideanSpace ℂ (Fin d)`, conjugate symmetry of
eigenpairs, normal-mode ansatz equivalence, and temporal growth/decay/neutrality trichotomy.

## Main declarations

* Conservative convection: `divOuterProd`, `divOuterProd_eq_directionalConvection_add_smul`,
  `divOuterProd_eq_directionalConvection`, `divOuterProd_add_left`, `divOuterProd_add_right`,
  `divOuterProd_sub_left`, `divOuterProd_sub_right`, `divOuterProd_const_smul_left`,
  `divOuterProd_const_smul_right`, `divOuterProd_zero_left`, `divOuterProd_zero_right`,
  `divOuterProd_add_self`, `divLinearizedConvection`, `divLinearizedConvection_comm`,
  `divLinearizedConvection_eq_linearizedConvection`, `divOuterProd_add_self_sub`.
* Box integration by parts: `integral_inner_divOuterProd_euclideanBox`,
  `integral_inner_divOuterProd_self_euclideanBox`,
  `integral_inner_divLinearizedConvection_euclideanBox`.
* Complexified Euclidean vector fields and operators: `vecRe`, `vecIm`, `ofRealVec`, `vecConj`,
  `complexSpatialGrad`, `complexSpatialDiv`, `complexDivOuterProd`, `complexDivOuterProdRight`,
  `linearizedOperatorReal`, `complexLinearizedOperator`, `vecRe_complexLinearizedOperator`,
  `vecIm_complexLinearizedOperator`, `vecConj_complexLinearizedOperator`,
  `IsLinearizedSpectralEigenpair`, `isLinearizedSpectralEigenpair_def`,
  `isLinearizedSpectralEigenpair_iff`, `IsLinearizedSpectralEigenpair.conj`.
* Normal-mode equivalence and stability trichotomy: `normalModeVel`, `normalModePress`,
  `timeDerivVec_normalModeVel`, `normalMode_solves_linearized_iff`, `norm_exp_smul_eq`,
  `tendsto_norm_exp_smul_zero`, `tendsto_norm_exp_smul_atTop`, `norm_exp_smul_eq_of_re_eq_zero`.
* Planar Couette shear flow on `EuclideanSpace ℝ (Fin 2)`: `couetteShear2D`,
  `divOuterProd_couetteShear2D_self`, `divLinearizedConvection_couetteShear2D_not_selfAdjoint`.

All public declarations above lie in `namespace PaperLib.Analysis.PDE`.

## References

* Dmitri Lomasov, Petr Vabishchevich, *Stability analysis of the steady solution for
  incompressible lid-driven cavity flow*, arXiv:2610.21721 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Set TauCeti.PDE TopologicalSpace
open scoped _root_.ContDiff RealInnerProductSpace Topology

/-! ### Conservative-Form Convection and Linearization on `EuclideanSpace ℝ (Fin d)` -/

section ConservativeConvection

variable {d : ℕ} {u u₁ u₂ v v₁ v₂ U w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x : EuclideanSpace ℝ (Fin d)}

private lemma diffAt_mul_coord (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i j : Fin d) : DifferentiableAt ℝ (fun y ↦ u y i * v y j) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu).fun_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv)

/-- Conservative-form convection `div (u ⊗ v)` at `x`, defined via `divMatrix` of the canonical
rank-one outer product `Matrix.vecMulVec (u y) (v y)`:
`(divOuterProd u v x) i = ∑ j, ∂_j (u_i v_j)(x)`. -/
@[expose] def divOuterProd (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  divMatrix (fun y ↦ Matrix.vecMulVec (u y) (v y)) x

theorem divOuterProd_def (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divOuterProd u v x = divMatrix (fun y ↦ Matrix.vecMulVec (u y) (v y)) x := rfl

@[simp, grind =]
theorem divOuterProd_apply (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    divOuterProd u v x i = ∑ j : Fin d, partialDeriv j (fun y ↦ u y i * v y j) x := rfl

@[simp]
theorem divOuterProd_zero_left (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : divOuterProd 0 v x = 0 := by ext i; simp [divOuterProd_apply]

@[simp]
theorem divOuterProd_zero_right (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : divOuterProd u 0 x = 0 := by ext i; simp [divOuterProd_apply]

/-- Product-rule expansion of conservative convection:
`div (u ⊗ v) x = (v · ∇) u x + (div v x) • u x`. -/
theorem divOuterProd_eq_directionalConvection_add_smul
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divOuterProd u v x = directionalConvection v u x + spatialDiv v x • u x := by
  ext i
  rw [divOuterProd_apply, PiLp.add_apply, directionalConvection_coord_apply hu i,
    PiLp.smul_apply, smul_eq_mul, spatialDiv_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hvj : DifferentiableAt ℝ (fun y ↦ v y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv
  rw [partialDeriv_fun_mul j hui hvj]; ring

/-- When `spatialDiv v x = 0`, conservative convection `div (u ⊗ v)` equals `(v · ∇) u`. -/
theorem divOuterProd_eq_directionalConvection
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hdiv : spatialDiv v x = 0) :
    divOuterProd u v x = directionalConvection v u x := by
  rw [divOuterProd_eq_directionalConvection_add_smul hu hv, hdiv, zero_smul, add_zero]

/-- On the diagonal `u = v`, `div (u ⊗ u) x = (u · ∇) u x + (div u x) • u x`. -/
theorem divOuterProd_self_eq (hu : DifferentiableAt ℝ u x) :
    divOuterProd u u x = directionalConvection u u x + spatialDiv u x • u x :=
  divOuterProd_eq_directionalConvection_add_smul hu hu

/-- Left additivity of `divOuterProd` at a common differentiability point. -/
theorem divOuterProd_add_left (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hv : DifferentiableAt ℝ v x) :
    divOuterProd (fun y ↦ u₁ y + u₂ y) v x = divOuterProd u₁ v x + divOuterProd u₂ v x := by
  ext i
  rw [divOuterProd_apply, PiLp.add_apply, divOuterProd_apply, divOuterProd_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ (u₁ y + u₂ y) i * v y j) = fun y ↦ u₁ y i * v y j + u₂ y i * v y j := by
    ext y; simp [add_mul]
  rw [heq, partialDeriv_add j (diffAt_mul_coord hu₁ hv i j) (diffAt_mul_coord hu₂ hv i j)]

/-- Right additivity of `divOuterProd` at a common differentiability point. -/
theorem divOuterProd_add_right (hu : DifferentiableAt ℝ u x) (hv₁ : DifferentiableAt ℝ v₁ x)
    (hv₂ : DifferentiableAt ℝ v₂ x) :
    divOuterProd u (fun y ↦ v₁ y + v₂ y) x = divOuterProd u v₁ x + divOuterProd u v₂ x := by
  ext i
  rw [divOuterProd_apply, PiLp.add_apply, divOuterProd_apply, divOuterProd_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ u y i * (v₁ y + v₂ y) j) = fun y ↦ u y i * v₁ y j + u y i * v₂ y j := by
    ext y; simp [mul_add]
  rw [heq, partialDeriv_add j (diffAt_mul_coord hu hv₁ i j) (diffAt_mul_coord hu hv₂ i j)]

/-- Left subtractivity of `divOuterProd` at a common differentiability point. -/
theorem divOuterProd_sub_left (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hv : DifferentiableAt ℝ v x) :
    divOuterProd (fun y ↦ u₁ y - u₂ y) v x = divOuterProd u₁ v x - divOuterProd u₂ v x := by
  ext i
  rw [divOuterProd_apply, PiLp.sub_apply, divOuterProd_apply, divOuterProd_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ (u₁ y - u₂ y) i * v y j) = fun y ↦ u₁ y i * v y j - u₂ y i * v y j := by
    ext y; simp [sub_mul]
  rw [heq, partialDeriv_sub j (diffAt_mul_coord hu₁ hv i j) (diffAt_mul_coord hu₂ hv i j)]

/-- Right subtractivity of `divOuterProd` at a common differentiability point. -/
theorem divOuterProd_sub_right (hu : DifferentiableAt ℝ u x) (hv₁ : DifferentiableAt ℝ v₁ x)
    (hv₂ : DifferentiableAt ℝ v₂ x) :
    divOuterProd u (fun y ↦ v₁ y - v₂ y) x = divOuterProd u v₁ x - divOuterProd u v₂ x := by
  ext i
  rw [divOuterProd_apply, PiLp.sub_apply, divOuterProd_apply, divOuterProd_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ u y i * (v₁ y - v₂ y) j) = fun y ↦ u y i * v₁ y j - u y i * v₂ y j := by
    ext y; simp [mul_sub]
  rw [heq, partialDeriv_sub j (diffAt_mul_coord hu hv₁ i j) (diffAt_mul_coord hu hv₂ i j)]

/-- Left constant scalar homogeneity of `divOuterProd`. -/
theorem divOuterProd_const_smul_left (c : ℝ) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    divOuterProd (fun y ↦ c • u y) v x = c • divOuterProd u v x := by
  ext i
  rw [divOuterProd_apply, PiLp.smul_apply, smul_eq_mul, divOuterProd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ (c • u y) i * v y j) = fun y ↦ c • (u y i * v y j) := by
    ext y; simp [mul_assoc]
  rw [heq, partialDeriv_const_smul j c (diffAt_mul_coord hu hv i j), smul_eq_mul]

/-- Right constant scalar homogeneity of `divOuterProd`. -/
theorem divOuterProd_const_smul_right (c : ℝ) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    divOuterProd u (fun y ↦ c • v y) x = c • divOuterProd u v x := by
  ext i
  rw [divOuterProd_apply, PiLp.smul_apply, smul_eq_mul, divOuterProd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ u y i * (c • v y) j) = fun y ↦ c • (u y i * v y j) := by
    ext y; simp [mul_left_comm]
  rw [heq, partialDeriv_const_smul j c (diffAt_mul_coord hu hv i j), smul_eq_mul]

/-- Conservative-form linearized convective operator `div (U ⊗ v) + div (v ⊗ U)` at `x`. -/
@[expose] def divLinearizedConvection (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  divOuterProd U v x + divOuterProd v U x

@[simp, grind =]
theorem divLinearizedConvection_apply (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divLinearizedConvection U v x = divOuterProd U v x + divOuterProd v U x := rfl

/-- Symmetry of conservative-form linearized convection in its two arguments. -/
theorem divLinearizedConvection_comm (U v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divLinearizedConvection U v x = divLinearizedConvection v U x := by
  rw [divLinearizedConvection_apply, divLinearizedConvection_apply, add_comm]

/-- Right additivity of `divLinearizedConvection` at a common differentiability point. -/
theorem divLinearizedConvection_add_right (hU : DifferentiableAt ℝ U x)
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    divLinearizedConvection U (fun y ↦ v₁ y + v₂ y) x =
      divLinearizedConvection U v₁ x + divLinearizedConvection U v₂ x := by
  rw [divLinearizedConvection_apply, divOuterProd_add_right hU hv₁ hv₂,
    divOuterProd_add_left hv₁ hv₂ hU, divLinearizedConvection_apply,
    divLinearizedConvection_apply]
  abel

/-- Right constant scalar homogeneity of `divLinearizedConvection`. -/
theorem divLinearizedConvection_const_smul_right (c : ℝ) (hU : DifferentiableAt ℝ U x)
    (hv : DifferentiableAt ℝ v x) :
    divLinearizedConvection U (fun y ↦ c • v y) x = c • divLinearizedConvection U v x := by
  rw [divLinearizedConvection_apply, divOuterProd_const_smul_right c hU hv,
    divOuterProd_const_smul_left c hv hU, divLinearizedConvection_apply, smul_add]

/-- General decomposition relating conservative and non-conservative linearized convection. -/
theorem divLinearizedConvection_eq_linearizedConvection_add (hU : DifferentiableAt ℝ U x)
    (hv : DifferentiableAt ℝ v x) :
    divLinearizedConvection U v x =
      linearizedConvection U v x + spatialDiv v x • U x + spatialDiv U x • v x := by
  rw [divLinearizedConvection_apply, divOuterProd_eq_directionalConvection_add_smul hU hv,
    divOuterProd_eq_directionalConvection_add_smul hv hU, linearizedConvection_apply]
  abel

/-- When `U` and `v` are divergence-free at `x`, `divLinearizedConvection U v x` equals
`linearizedConvection U v x`. -/
theorem divLinearizedConvection_eq_linearizedConvection (hU : DifferentiableAt ℝ U x)
    (hv : DifferentiableAt ℝ v x) (hU_div : spatialDiv U x = 0) (hv_div : spatialDiv v x = 0) :
    divLinearizedConvection U v x = linearizedConvection U v x := by
  rw [divLinearizedConvection_eq_linearizedConvection_add hU hv, hU_div, hv_div, zero_smul,
    zero_smul, add_zero, add_zero]

/-- Exact quadratic perturbation expansion of conservative convection:
`div ((U + v) ⊗ (U + v)) = div (U ⊗ U) + div (U ⊗ v) + div (v ⊗ U) + div (v ⊗ v)`. -/
theorem divOuterProd_add_self (hU : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ v x) :
    divOuterProd (fun y ↦ U y + v y) (fun y ↦ U y + v y) x =
      divOuterProd U U x + divOuterProd U v x + divOuterProd v U x + divOuterProd v v x := by
  rw [divOuterProd_add_left hU hv (hU.fun_add hv), divOuterProd_add_right hU hU hv,
    divOuterProd_add_right hv hU hv]
  abel

/-- Exact nonlinear convection difference identity separating linear and quadratic terms:
`div ((U + v) ⊗ (U + v)) - div (U ⊗ U) = divLinearizedConvection U v + div (v ⊗ v)`. -/
theorem divOuterProd_add_self_sub (hU : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ v x) :
    divOuterProd (fun y ↦ U y + v y) (fun y ↦ U y + v y) x - divOuterProd U U x =
      divLinearizedConvection U v x + divOuterProd v v x := by
  rw [divOuterProd_add_self hU hv, divLinearizedConvection_apply]
  abel

end ConservativeConvection

/-! ### Box Integration by Parts for Conservative Convection -/

section BoxIntegrationByParts

variable {d : ℕ}

/-- Pointwise divergence identity behind conservative-convection integration by parts:
`div (⟪u, w⟫ • v) = ⟪div (u ⊗ v), w⟫ + ⟪u, (v · ∇) w⟫`. -/
theorem spatialDiv_inner_smul_eq_add
    {u v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    spatialDiv (fun y ↦ ⟪u y, w y⟫_ℝ • v y) x =
      ⟪divOuterProd u v x, w x⟫_ℝ + ⟪u x, directionalConvection v w x⟫_ℝ := by
  rw [spatialDiv_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, divOuterProd_apply]
  have h1 : ∀ j : Fin d, partialDeriv j (fun y ↦ (⟪u y, w y⟫_ℝ • v y) j) x =
      ∑ i : Fin d, (partialDeriv j (fun y ↦ u y i * v y j) x * w x i +
        u x i * (v x j * partialDeriv j (fun y ↦ w y i) x)) := by
    intro j
    have hfn : (fun y ↦ (⟪u y, w y⟫_ℝ • v y) j) =
        fun y ↦ ∑ i : Fin d, (u y i * v y j) * w y i := by
      ext y
      rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfn]
    have hdiff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (u y i * v y j) * w y i) x := fun i ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv)).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hw)
    rw [partialDeriv_sum Finset.univ j (fun i _ ↦ hdiff i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have huv : DifferentiableAt ℝ (fun y ↦ u y i * v y j) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv)
    have hwi : DifferentiableAt ℝ (fun y ↦ w y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hw
    rw [partialDeriv_fun_mul j huv hwi]; ring
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [directionalConvection_coord_apply hw i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma contDiffOn_divOuterProd_zero {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U) :
    ContDiffOn ℝ 0 (divOuterProd u v) U := by
  have hcoord : ∀ i : Fin d, ContDiffOn ℝ 0 (fun x ↦ divOuterProd u v x i) U := fun i ↦ by
    have hfn : (fun x ↦ divOuterProd u v x i) =
        fun x ↦ ∑ j : Fin d, partialDeriv j (fun y ↦ u y i * v y j) x := by
      ext x; exact divOuterProd_apply u v x i
    rw [hfn]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hui : ContDiffOn ℝ 1 (fun y ↦ u y i) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu (mapsTo_univ _ _)
    have hvj : ContDiffOn ℝ 1 (fun y ↦ v y j) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hv (mapsTo_univ _ _)
    exact ContDiffOn.partialDeriv (hui.mul hvj) hU (m := 0) (by norm_num) j
  have hvec : divOuterProd u v =
      fun x ↦ ∑ i : Fin d, (divOuterProd u v x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext x k
    change divOuterProd u v x k =
      (EuclideanSpace.proj (𝕜 := ℝ) k)
        (∑ i : Fin d, (divOuterProd u v x i) • EuclideanSpace.single i (1 : ℝ))
    rw [map_sum]
    simp [PiLp.single_apply]
  rw [hvec]
  exact ContDiffOn.sum fun i _ ↦ (hcoord i).smul contDiffOn_const

private lemma contDiffOn_directionalConvection_zero {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiffOn ℝ 1 v U) (hw : ContDiffOn ℝ 1 w U) :
    ContDiffOn ℝ 0 (directionalConvection v w) U := by
  have hfn : directionalConvection v w = fun x ↦ (fderiv ℝ w x) (v x) :=
    funext fun x ↦ directionalConvection_apply v w x
  rw [hfn]
  have hw' : ContDiffOn ℝ 0 (fderiv ℝ w) U := fun x hx ↦
    ((hw.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0) (by norm_num)).contDiffWithinAt
  exact hw'.clm_apply (hv.of_le (by norm_num))

/-- **Integration by parts for conservative convection on a rectangular box.**
For `C¹` vector fields `u, v, w` on an open neighborhood `Ω` of `euclideanBox a b` (`a ≤ b`) such
that `⟪u, w⟫ • v` vanishes on `frontier (euclideanBox a b)`,
`∫ x in euclideanBox a b, ⟪divOuterProd u v x, w x⟫_ℝ =
  -∫ x in euclideanBox a b, ⟪u x, directionalConvection v w x⟫_ℝ`. -/
theorem integral_inner_divOuterProd_euclideanBox
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hsub : euclideanBox a b ⊆ Ω)
    {u v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω) (hw : ContDiffOn ℝ 1 w Ω)
    (hbdy : ∀ x ∈ frontier (euclideanBox a b), ⟪u x, w x⟫_ℝ • v x = 0) :
    ∫ x in euclideanBox a b, ⟪divOuterProd u v x, w x⟫_ℝ =
      -∫ x in euclideanBox a b, ⟪u x, directionalConvection v w x⟫_ℝ := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ⟪u y, w y⟫_ℝ • v y
  have hφ : ContDiffOn ℝ 1 φ Ω := (hu.inner ℝ hw).smul hv
  have hdiv_cd : ContDiffOn ℝ 0 (spatialDiv φ) Ω := by
    have hEq : spatialDiv φ = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ φ y i) x := rfl
    rw [hEq]
    exact ContDiffOn.sum fun i _ ↦
      ContDiffOn.partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hφ (mapsTo_univ _ _))
        hΩ (m := 0) (by norm_num) i
  have hzero : ∫ x in euclideanBox a b, spatialDiv φ x = 0 :=
    integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier hab
      (hφ.continuousOn.mono hsub)
      ((hφ.differentiableOn one_ne_zero).mono (interior_subset.trans hsub))
      ((hdiv_cd.continuousOn.mono hsub).integrableOn_compact (isCompact_euclideanBox a b)) hbdy
  have hpw : ∀ x ∈ euclideanBox a b, spatialDiv φ x =
      ⟪divOuterProd u v x, w x⟫_ℝ + ⟪u x, directionalConvection v w x⟫_ℝ := fun x hx ↦
    spatialDiv_inner_smul_eq_add
      ((hu.contDiffAt (hΩ.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      ((hv.contDiffAt (hΩ.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      ((hw.contDiffAt (hΩ.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
  have hint1 : IntegrableOn (fun x ↦ ⟪divOuterProd u v x, w x⟫_ℝ) (euclideanBox a b) volume :=
    (((contDiffOn_divOuterProd_zero hΩ hu hv).inner ℝ (hw.of_le (by norm_num))).continuousOn.mono
      hsub).integrableOn_compact (isCompact_euclideanBox a b)
  have hint2 :
      IntegrableOn (fun x ↦ ⟪u x, directionalConvection v w x⟫_ℝ) (euclideanBox a b) volume :=
    (((hu.of_le (by norm_num)).inner ℝ (contDiffOn_directionalConvection_zero hΩ hv
      hw)).continuousOn.mono hsub).integrableOn_compact (isCompact_euclideanBox a b)
  rw [setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet hpw,
    integral_add hint1 hint2] at hzero
  linarith

/-- **Energy cancellation of conservative transport by a solenoidal flow on a rectangular box.** -/
theorem integral_inner_divOuterProd_self_euclideanBox
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hsub : euclideanBox a b ⊆ Ω)
    {U u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU : ContDiffOn ℝ 1 U Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hU_div : ∀ x ∈ euclideanBox a b, spatialDiv U x = 0)
    (hbdy : ∀ x ∈ frontier (euclideanBox a b), u x = 0) :
    ∫ x in euclideanBox a b, ⟪divOuterProd u U x, u x⟫_ℝ = 0 := by
  have hibp := integral_inner_divOuterProd_euclideanBox hab hΩ hsub hu hU hu (fun x hx ↦ by
    simp [hbdy x hx])
  have hcongr : ∫ x in euclideanBox a b, ⟪u x, directionalConvection U u x⟫_ℝ =
      ∫ x in euclideanBox a b, ⟪divOuterProd u U x, u x⟫_ℝ := by
    refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x hx ↦ ?_
    rw [divOuterProd_eq_directionalConvection
      ((hu.contDiffAt (hΩ.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      ((hU.contDiffAt (hΩ.mem_nhds (hsub hx))).differentiableAt one_ne_zero) (hU_div x hx),
      real_inner_comm]
  linarith

/-- **Quadratic form decomposition of conservative linearized convection on a rectangular box.**
For a solenoidal base flow `U` and a `C¹` perturbation `u` vanishing on
`frontier (euclideanBox a b)`, the transport contribution `div (u ⊗ U)` cancels, leaving only
`div (U ⊗ u)`. -/
theorem integral_inner_divLinearizedConvection_euclideanBox
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hsub : euclideanBox a b ⊆ Ω)
    {U u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU : ContDiffOn ℝ 1 U Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hU_div : ∀ x ∈ euclideanBox a b, spatialDiv U x = 0)
    (hbdy : ∀ x ∈ frontier (euclideanBox a b), u x = 0) :
    ∫ x in euclideanBox a b, ⟪divLinearizedConvection U u x, u x⟫_ℝ =
      ∫ x in euclideanBox a b, ⟪divOuterProd U u x, u x⟫_ℝ := by
  have hint1 : IntegrableOn (fun x ↦ ⟪divOuterProd U u x, u x⟫_ℝ) (euclideanBox a b) volume :=
    (((contDiffOn_divOuterProd_zero hΩ hU hu).inner ℝ (hu.of_le (by norm_num))).continuousOn.mono
      hsub).integrableOn_compact (isCompact_euclideanBox a b)
  have hint2 : IntegrableOn (fun x ↦ ⟪divOuterProd u U x, u x⟫_ℝ) (euclideanBox a b) volume :=
    (((contDiffOn_divOuterProd_zero hΩ hu hU).inner ℝ (hu.of_le (by norm_num))).continuousOn.mono
      hsub).integrableOn_compact (isCompact_euclideanBox a b)
  have hpw : ∀ x ∈ euclideanBox a b, ⟪divLinearizedConvection U u x, u x⟫_ℝ =
      ⟪divOuterProd U u x, u x⟫_ℝ + ⟪divOuterProd u U x, u x⟫_ℝ := fun x _ ↦ by
    rw [divLinearizedConvection_apply, inner_add_left]
  rw [setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet hpw,
    integral_add hint1 hint2,
    integral_inner_divOuterProd_self_euclideanBox hab hΩ hsub hU hu hU_div hbdy, add_zero]

end BoxIntegrationByParts

/-! ### Complexified Vector Fields, Differential Operators, and Eigenpair Symmetry -/

section ComplexVectorCalculus

variable {d : ℕ}

/-- Real part of a complex Euclidean vector in `EuclideanSpace ℂ (Fin d)`. -/
@[expose] def vecRe (u : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (u i).re

/-- Imaginary part of a complex Euclidean vector in `EuclideanSpace ℂ (Fin d)`. -/
@[expose] def vecIm (u : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (u i).im

/-- Canonical real-to-complex embedding `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)`. -/
@[expose] def ofRealVec (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ (u i : ℂ)

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin d)`. -/
@[expose] def vecConj (u : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ star (u i)

theorem vecRe_def (u : EuclideanSpace ℂ (Fin d)) :
    vecRe u = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (u i).re := rfl

theorem vecIm_def (u : EuclideanSpace ℂ (Fin d)) :
    vecIm u = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (u i).im := rfl

theorem ofRealVec_def (u : EuclideanSpace ℝ (Fin d)) :
    ofRealVec u = (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ (u i : ℂ) := rfl

theorem vecConj_def (u : EuclideanSpace ℂ (Fin d)) :
    vecConj u = (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ star (u i) := rfl

@[simp, grind =] theorem vecRe_apply (u : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    vecRe u i = (u i).re := rfl

@[simp, grind =] theorem vecIm_apply (u : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    vecIm u i = (u i).im := rfl

@[simp, grind =] theorem ofRealVec_apply (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ofRealVec u i = (u i : ℂ) := rfl

@[simp, grind =] theorem vecConj_apply (u : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    vecConj u i = star (u i) := rfl

@[simp] theorem vecRe_zero : vecRe (0 : EuclideanSpace ℂ (Fin d)) = 0 := by ext i; simp

@[simp] theorem vecIm_zero : vecIm (0 : EuclideanSpace ℂ (Fin d)) = 0 := by ext i; simp

@[simp] theorem ofRealVec_zero : ofRealVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp

@[simp] theorem vecConj_zero : vecConj (0 : EuclideanSpace ℂ (Fin d)) = 0 := by ext i; simp

@[simp] theorem vecRe_add (u v : EuclideanSpace ℂ (Fin d)) :
    vecRe (u + v) = vecRe u + vecRe v := by ext i; simp

@[simp] theorem vecIm_add (u v : EuclideanSpace ℂ (Fin d)) :
    vecIm (u + v) = vecIm u + vecIm v := by ext i; simp

@[simp] theorem vecRe_sub (u v : EuclideanSpace ℂ (Fin d)) :
    vecRe (u - v) = vecRe u - vecRe v := by ext i; simp

@[simp] theorem vecIm_sub (u v : EuclideanSpace ℂ (Fin d)) :
    vecIm (u - v) = vecIm u - vecIm v := by ext i; simp

@[simp] theorem vecRe_neg (u : EuclideanSpace ℂ (Fin d)) : vecRe (-u) = -vecRe u := by ext i; simp

@[simp] theorem vecIm_neg (u : EuclideanSpace ℂ (Fin d)) : vecIm (-u) = -vecIm u := by ext i; simp

@[simp] theorem vecRe_smul_real (c : ℝ) (u : EuclideanSpace ℂ (Fin d)) :
    vecRe (c • u) = c • vecRe u := by ext i; simp

@[simp] theorem vecIm_smul_real (c : ℝ) (u : EuclideanSpace ℂ (Fin d)) :
    vecIm (c • u) = c • vecIm u := by ext i; simp

theorem vecRe_smul_complex (c : ℂ) (u : EuclideanSpace ℂ (Fin d)) :
    vecRe (c • u) = c.re • vecRe u - c.im • vecIm u := by ext i; simp [Complex.mul_re]

theorem vecIm_smul_complex (c : ℂ) (u : EuclideanSpace ℂ (Fin d)) :
    vecIm (c • u) = c.re • vecIm u + c.im • vecRe u := by ext i; simp [Complex.mul_im]

@[simp]
theorem ofRealVec_vecRe_add_I_smul_vecIm (u : EuclideanSpace ℂ (Fin d)) :
    ofRealVec (vecRe u) + Complex.I • ofRealVec (vecIm u) = u := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofRealVec_apply, vecRe_apply,
    vecIm_apply]
  rw [mul_comm, Complex.re_add_im]

@[simp] theorem vecRe_vecConj (u : EuclideanSpace ℂ (Fin d)) :
    vecRe (vecConj u) = vecRe u := by ext i; simp

@[simp] theorem vecIm_vecConj (u : EuclideanSpace ℂ (Fin d)) :
    vecIm (vecConj u) = -vecIm u := by ext i; simp

@[simp] theorem vecConj_vecConj (u : EuclideanSpace ℂ (Fin d)) :
    vecConj (vecConj u) = u := by ext i; simp

@[simp] theorem vecConj_add (u v : EuclideanSpace ℂ (Fin d)) :
    vecConj (u + v) = vecConj u + vecConj v := by ext i; simp

@[simp] theorem vecConj_sub (u v : EuclideanSpace ℂ (Fin d)) :
    vecConj (u - v) = vecConj u - vecConj v := by ext i; simp

@[simp] theorem vecConj_neg (u : EuclideanSpace ℂ (Fin d)) :
    vecConj (-u) = -vecConj u := by ext i; simp

@[simp] theorem vecConj_smul_complex (c : ℂ) (u : EuclideanSpace ℂ (Fin d)) :
    vecConj (c • u) = star c • vecConj u := by ext i; simp

@[simp] theorem vecConj_smul_real (c : ℝ) (u : EuclideanSpace ℂ (Fin d)) :
    vecConj (c • u) = c • vecConj u := by ext i; simp

@[simp] theorem vecConj_eq_zero_iff (u : EuclideanSpace ℂ (Fin d)) : vecConj u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by simpa using congrArg vecConj h, fun h ↦ by simp [h]⟩

/-- Coordinatewise conjugation is an isometry on `EuclideanSpace ℂ (Fin d)`. -/
@[simp]
theorem norm_vecConj (u : EuclideanSpace ℂ (Fin d)) : ‖vecConj u‖ = ‖u‖ := by
  simp only [EuclideanSpace.norm_eq, vecConj_apply, RCLike.star_def, Complex.norm_conj]

/-- Coordinatewise conjugation conjugates the Hermitian inner product on `EuclideanSpace ℂ (Fin d)`.
-/
theorem inner_vecConj (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪vecConj u, vecConj v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, vecConj_apply, Pi.star_apply, star_sum, star_mul', star_star]

/-- Continuous `ℝ`-linear map `vecReCLM` realizing `vecRe`. -/
@[expose] def vecReCLM (d : ℕ) : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := vecRe, map_add' := vecRe_add, map_smul' := vecRe_smul_real }

/-- Continuous `ℝ`-linear map `vecImCLM` realizing `vecIm`. -/
@[expose] def vecImCLM (d : ℕ) : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := vecIm, map_add' := vecIm_add, map_smul' := vecIm_smul_real }

/-- Continuous `ℝ`-linear map `vecConjCLM` realizing `vecConj`. -/
@[expose] def vecConjCLM (d : ℕ) : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := vecConj, map_add' := vecConj_add, map_smul' := vecConj_smul_real }

@[simp] theorem vecReCLM_apply (u : EuclideanSpace ℂ (Fin d)) : vecReCLM d u = vecRe u := rfl

@[simp] theorem vecImCLM_apply (u : EuclideanSpace ℂ (Fin d)) : vecImCLM d u = vecIm u := rfl

@[simp] theorem vecConjCLM_apply (u : EuclideanSpace ℂ (Fin d)) : vecConjCLM d u = vecConj u := rfl

private lemma partialDeriv_complex_re {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hf : DifferentiableAt ℝ f x) :
    (partialDeriv i f x).re = partialDeriv i (fun y ↦ (f y).re) x :=
  (partialDeriv_comp_clm Complex.reCLM i hf).symm

private lemma partialDeriv_complex_im {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hf : DifferentiableAt ℝ f x) :
    (partialDeriv i f x).im = partialDeriv i (fun y ↦ (f y).im) x :=
  (partialDeriv_comp_clm Complex.imCLM i hf).symm

private lemma partialDeriv_complex_conj {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hf : DifferentiableAt ℝ f x) :
    star (partialDeriv i f x) = partialDeriv i (fun y ↦ star (f y)) x :=
  (partialDeriv_comp_clm Complex.conjCLE.toContinuousLinearMap i hf).symm

private lemma partialDeriv_complex_const_mul {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (c : ℂ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x :=
  partialDeriv_comp_clm ((ContinuousLinearMap.mul ℝ ℂ c) : ℂ →L[ℝ] ℂ) i hf

private lemma differentiableAt_complex_coord
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp x hu

private lemma diffAt_ofReal_coord {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hU : DifferentiableAt ℝ U x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ (U y i : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hU)

/-- Complexified spatial gradient of a complex scalar field `p : EuclideanSpace ℝ (Fin d) → ℂ`. -/
@[expose] def complexSpatialGrad (p : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ partialDeriv i p x

theorem complexSpatialGrad_def (p : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexSpatialGrad p x = (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ partialDeriv i p x := rfl

@[simp, grind =]
theorem complexSpatialGrad_apply (p : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    complexSpatialGrad p x i = partialDeriv i p x := rfl

/-- Complexified spatial divergence of `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)`.
-/
@[expose] def complexSpatialDiv (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x

@[simp, grind =]
theorem complexSpatialDiv_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    complexSpatialDiv u x = ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := rfl

/-- Complexified conservative convection `div (U ⊗ u)` with real base flow `U` on the left. -/
@[expose] def complexDivOuterProd (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦
    ∑ j : Fin d, partialDeriv j (fun y ↦ (U y i : ℂ) * u y j) x

/-- Complexified conservative convection `div (u ⊗ U)` with real base flow `U` on the right. -/
@[expose] def complexDivOuterProdRight (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦
    ∑ j : Fin d, partialDeriv j (fun y ↦ u y i * (U y j : ℂ)) x

theorem complexDivOuterProd_def (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    complexDivOuterProd U u x = (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦
      ∑ j : Fin d, partialDeriv j (fun y ↦ (U y i : ℂ) * u y j) x := rfl

theorem complexDivOuterProdRight_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    complexDivOuterProdRight u U x = (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦
      ∑ j : Fin d, partialDeriv j (fun y ↦ u y i * (U y j : ℂ)) x := rfl

@[simp, grind =]
theorem complexDivOuterProd_apply (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    complexDivOuterProd U u x i =
      ∑ j : Fin d, partialDeriv j (fun y ↦ (U y i : ℂ) * u y j) x := rfl

@[simp, grind =]
theorem complexDivOuterProdRight_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    complexDivOuterProdRight u U x i =
      ∑ j : Fin d, partialDeriv j (fun y ↦ u y i * (U y j : ℂ)) x := rfl

/-- Real-valued linearized Navier–Stokes spatial operator
`ℒ(U) u = -div (U ⊗ u) - div (u ⊗ U) + Re⁻¹ • Δ u`. -/
@[expose] def linearizedOperatorReal (Re : ℝ)
    (U u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -divOuterProd U u x - divOuterProd u U x + Re⁻¹ • Δ u x

@[simp, grind =]
theorem linearizedOperatorReal_apply (Re : ℝ)
    (U u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    linearizedOperatorReal Re U u x =
      -divOuterProd U u x - divOuterProd u U x + Re⁻¹ • Δ u x := rfl

/-- Complexified linearized Navier–Stokes spatial operator
`ℒ(U) u = -div (U ⊗ u) - div (u ⊗ U) + Re⁻¹ • Δ u` on `EuclideanSpace ℂ (Fin d)`. -/
@[expose] def complexLinearizedOperator (Re : ℝ)
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  -complexDivOuterProd U u x - complexDivOuterProdRight u U x + Re⁻¹ • Δ u x

@[simp, grind =]
theorem complexLinearizedOperator_apply (Re : ℝ)
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    complexLinearizedOperator Re U u x =
      -complexDivOuterProd U u x - complexDivOuterProdRight u U x + Re⁻¹ • Δ u x := rfl

theorem vecRe_complexSpatialGrad {p : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    vecRe (complexSpatialGrad p x) = spatialGrad (fun y ↦ (p y).re) x := by
  ext i; exact partialDeriv_complex_re i hp

theorem vecIm_complexSpatialGrad {p : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    vecIm (complexSpatialGrad p x) = spatialGrad (fun y ↦ (p y).im) x := by
  ext i; exact partialDeriv_complex_im i hp

theorem vecConj_complexSpatialGrad {p : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    vecConj (complexSpatialGrad p x) = complexSpatialGrad (fun y ↦ star (p y)) x := by
  ext i; exact partialDeriv_complex_conj i hp

theorem complexSpatialGrad_const_mul (c : ℂ) {p : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    complexSpatialGrad (fun y ↦ c * p y) x = c • complexSpatialGrad p x := by
  ext i; exact partialDeriv_complex_const_mul i c hp

theorem re_complexSpatialDiv {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    (complexSpatialDiv u x).re = spatialDiv (fun y ↦ vecRe (u y)) x := by
  rw [complexSpatialDiv_apply, spatialDiv_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDeriv_complex_re i (differentiableAt_complex_coord hu i)

theorem im_complexSpatialDiv {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    (complexSpatialDiv u x).im = spatialDiv (fun y ↦ vecIm (u y)) x := by
  rw [complexSpatialDiv_apply, spatialDiv_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDeriv_complex_im i (differentiableAt_complex_coord hu i)

theorem conj_complexSpatialDiv {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    star (complexSpatialDiv u x) = complexSpatialDiv (fun y ↦ vecConj (u y)) x := by
  rw [complexSpatialDiv_apply, complexSpatialDiv_apply, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDeriv_complex_conj i (differentiableAt_complex_coord hu i)

theorem complexSpatialDiv_const_smul (c : ℂ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    complexSpatialDiv (fun y ↦ c • u y) x = c * complexSpatialDiv u x := by
  rw [complexSpatialDiv_apply, complexSpatialDiv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      partialDeriv_complex_const_mul i c (differentiableAt_complex_coord hu i)

theorem vecRe_complexDivOuterProd {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    vecRe (complexDivOuterProd U u x) = divOuterProd U (fun y ↦ vecRe (u y)) x := by
  ext i
  rw [vecRe_apply, complexDivOuterProd_apply, divOuterProd_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_complex_re j ((diffAt_ofReal_coord hU i).fun_mul
    (differentiableAt_complex_coord hu j))]
  congr 1; ext y; simp [Complex.mul_re]

theorem vecIm_complexDivOuterProd {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    vecIm (complexDivOuterProd U u x) = divOuterProd U (fun y ↦ vecIm (u y)) x := by
  ext i
  rw [vecIm_apply, complexDivOuterProd_apply, divOuterProd_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_complex_im j ((diffAt_ofReal_coord hU i).fun_mul
    (differentiableAt_complex_coord hu j))]
  congr 1; ext y; simp [Complex.mul_im]

theorem vecRe_complexDivOuterProdRight {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    vecRe (complexDivOuterProdRight u U x) = divOuterProd (fun y ↦ vecRe (u y)) U x := by
  ext i
  rw [vecRe_apply, complexDivOuterProdRight_apply, divOuterProd_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_complex_re j ((differentiableAt_complex_coord hu i).fun_mul
    (diffAt_ofReal_coord hU j))]
  congr 1; ext y; simp [Complex.mul_re]

theorem vecIm_complexDivOuterProdRight {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    vecIm (complexDivOuterProdRight u U x) = divOuterProd (fun y ↦ vecIm (u y)) U x := by
  ext i
  rw [vecIm_apply, complexDivOuterProdRight_apply, divOuterProd_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_complex_im j ((differentiableAt_complex_coord hu i).fun_mul
    (diffAt_ofReal_coord hU j))]
  congr 1; ext y; simp [Complex.mul_im]

theorem vecConj_complexDivOuterProd {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    vecConj (complexDivOuterProd U u x) = complexDivOuterProd U (fun y ↦ vecConj (u y)) x := by
  ext i
  rw [vecConj_apply, complexDivOuterProd_apply, complexDivOuterProd_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_complex_conj j ((diffAt_ofReal_coord hU i).fun_mul
    (differentiableAt_complex_coord hu j))]
  congr 1; ext y; simp

theorem vecConj_complexDivOuterProdRight {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    vecConj (complexDivOuterProdRight u U x) =
      complexDivOuterProdRight (fun y ↦ vecConj (u y)) U x := by
  ext i
  rw [vecConj_apply, complexDivOuterProdRight_apply, complexDivOuterProdRight_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_complex_conj j ((differentiableAt_complex_coord hu i).fun_mul
    (diffAt_ofReal_coord hU j))]
  congr 1; ext y; simp

theorem complexDivOuterProd_const_smul (c : ℂ)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    complexDivOuterProd U (fun y ↦ c • u y) x = c • complexDivOuterProd U u x := by
  ext i
  rw [complexDivOuterProd_apply, PiLp.smul_apply, smul_eq_mul, complexDivOuterProd_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ (U y i : ℂ) * (c • u y) j) = fun y ↦ c * ((U y i : ℂ) * u y j) := by
    ext y; simp [mul_left_comm]
  rw [heq, partialDeriv_complex_const_mul j c ((diffAt_ofReal_coord hU i).fun_mul
    (differentiableAt_complex_coord hu j))]

theorem complexDivOuterProdRight_const_smul (c : ℂ)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : DifferentiableAt ℝ u x) :
    complexDivOuterProdRight (fun y ↦ c • u y) U x = c • complexDivOuterProdRight u U x := by
  ext i
  rw [complexDivOuterProdRight_apply, PiLp.smul_apply, smul_eq_mul, complexDivOuterProdRight_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y ↦ (c • u y) i * (U y j : ℂ)) = fun y ↦ c * (u y i * (U y j : ℂ)) := by
    ext y; simp [mul_assoc]
  rw [heq, partialDeriv_complex_const_mul j c ((differentiableAt_complex_coord hu i).fun_mul
    (diffAt_ofReal_coord hU j))]

theorem vecRe_laplacian {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    vecRe (Δ u x) = Δ (fun y ↦ vecRe (u y)) x :=
  (hu.laplacian_CLM_comp_left (l := vecReCLM d)).symm

theorem vecIm_laplacian {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    vecIm (Δ u x) = Δ (fun y ↦ vecIm (u y)) x :=
  (hu.laplacian_CLM_comp_left (l := vecImCLM d)).symm

theorem vecConj_laplacian {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    vecConj (Δ u x) = Δ (fun y ↦ vecConj (u y)) x :=
  (hu.laplacian_CLM_comp_left (l := vecConjCLM d)).symm

theorem laplacian_complex_const_smul (c : ℂ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y ↦ c • u y) x = c • Δ u x := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ c • v
        map_add' := fun v w ↦ smul_add c v w
        map_smul' := fun r v ↦ by
          change c • (r • v) = r • (c • v); rw [smul_comm] }
  exact hu.laplacian_CLM_comp_left (l := L)

/-- **Real-part splitting of the complexified linearized Navier–Stokes operator.** -/
theorem vecRe_complexLinearizedOperator (Re : ℝ)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : ContDiffAt ℝ 2 u x) :
    vecRe (complexLinearizedOperator Re U u x) =
      linearizedOperatorReal Re U (fun y ↦ vecRe (u y)) x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  rw [complexLinearizedOperator_apply, linearizedOperatorReal_apply, vecRe_add, vecRe_sub,
    vecRe_neg, vecRe_smul_real, vecRe_complexDivOuterProd hU hu1,
    vecRe_complexDivOuterProdRight hU hu1, vecRe_laplacian hu]

/-- **Imaginary-part splitting of the complexified linearized Navier–Stokes operator.** -/
theorem vecIm_complexLinearizedOperator (Re : ℝ)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : ContDiffAt ℝ 2 u x) :
    vecIm (complexLinearizedOperator Re U u x) =
      linearizedOperatorReal Re U (fun y ↦ vecIm (u y)) x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  rw [complexLinearizedOperator_apply, linearizedOperatorReal_apply, vecIm_add, vecIm_sub,
    vecIm_neg, vecIm_smul_real, vecIm_complexDivOuterProd hU hu1,
    vecIm_complexDivOuterProdRight hU hu1, vecIm_laplacian hu]

/-- **Complex-conjugate commutation of the complexified linearized Navier–Stokes operator.** -/
theorem vecConj_complexLinearizedOperator (Re : ℝ)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : ContDiffAt ℝ 2 u x) :
    vecConj (complexLinearizedOperator Re U u x) =
      complexLinearizedOperator Re U (fun y ↦ vecConj (u y)) x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  rw [complexLinearizedOperator_apply, complexLinearizedOperator_apply, vecConj_add, vecConj_sub,
    vecConj_neg, vecConj_smul_real, vecConj_complexDivOuterProd hU hu1,
    vecConj_complexDivOuterProdRight hU hu1, vecConj_laplacian hu]

theorem complexLinearizedOperator_const_smul (Re : ℝ) (c : ℂ)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hu : ContDiffAt ℝ 2 u x) :
    complexLinearizedOperator Re U (fun y ↦ c • u y) x =
      c • complexLinearizedOperator Re U u x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  rw [complexLinearizedOperator_apply, complexLinearizedOperator_apply,
    complexDivOuterProd_const_smul c hU hu1, complexDivOuterProdRight_const_smul c hU hu1,
    laplacian_complex_const_smul c hu, smul_add, smul_sub, smul_neg, smul_comm Re⁻¹ c]

/-- Linearized Navier–Stokes spectral eigenpair predicate on a domain `Ω` with boundary `Γ`,
requiring positive Reynolds number `0 < Re`, nontrivial spatial velocity mode
(`∃ x ∈ Ω, uBar x ≠ 0`), and integrability of the pressure eigenfunction `pBar` on `Ω`. -/
@[expose] def IsLinearizedSpectralEigenpair (Re : ℝ) (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℂ) (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (pBar : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  0 < Re ∧
  (∃ x ∈ Ω, uBar x ≠ 0) ∧
  (∀ x ∈ Ω, lam • uBar x - complexLinearizedOperator Re U uBar x +
    complexSpatialGrad pBar x = 0) ∧
  (∀ x ∈ Ω, complexSpatialDiv uBar x = 0) ∧
  (∀ x ∈ Γ, uBar x = 0) ∧
  IntegrableOn pBar Ω volume ∧
  (∫ x in Ω, pBar x = 0)

theorem isLinearizedSpectralEigenpair_def (Re : ℝ) (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℂ) (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (pBar : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar =
      (0 < Re ∧
        (∃ x ∈ Ω, uBar x ≠ 0) ∧
        (∀ x ∈ Ω, lam • uBar x - complexLinearizedOperator Re U uBar x +
          complexSpatialGrad pBar x = 0) ∧
        (∀ x ∈ Ω, complexSpatialDiv uBar x = 0) ∧
        (∀ x ∈ Γ, uBar x = 0) ∧
        IntegrableOn pBar Ω volume ∧
        (∫ x in Ω, pBar x = 0)) := rfl

@[grind =]
theorem isLinearizedSpectralEigenpair_iff (Re : ℝ) (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℂ) (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (pBar : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar ↔
      0 < Re ∧
      (∃ x ∈ Ω, uBar x ≠ 0) ∧
      (∀ x ∈ Ω, lam • uBar x - complexLinearizedOperator Re U uBar x +
        complexSpatialGrad pBar x = 0) ∧
      (∀ x ∈ Ω, complexSpatialDiv uBar x = 0) ∧
      (∀ x ∈ Γ, uBar x = 0) ∧
      IntegrableOn pBar Ω volume ∧
      (∫ x in Ω, pBar x = 0) := Iff.rfl

section SpectralEigenpair

variable {Re : ℝ} {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
  {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {lam : ℂ} {uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
  {pBar : EuclideanSpace ℝ (Fin d) → ℂ}

theorem IsLinearizedSpectralEigenpair.re_pos
    (h : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar) : 0 < Re := h.1

theorem IsLinearizedSpectralEigenpair.nontrivial
    (h : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar) :
    ∃ x ∈ Ω, uBar x ≠ 0 := h.2.1

theorem IsLinearizedSpectralEigenpair.momentum
    (h : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) :
    lam • uBar x - complexLinearizedOperator Re U uBar x + complexSpatialGrad pBar x = 0 :=
  h.2.2.1 x hx

theorem IsLinearizedSpectralEigenpair.incompressible
    (h : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : complexSpatialDiv uBar x = 0 :=
  h.2.2.2.1 x hx

theorem IsLinearizedSpectralEigenpair.boundary
    (h : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Γ) : uBar x = 0 :=
  h.2.2.2.2.1 x hx

theorem IsLinearizedSpectralEigenpair.integrableOn_pressure
    (h : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar) :
    IntegrableOn pBar Ω volume :=
  h.2.2.2.2.2.1

theorem IsLinearizedSpectralEigenpair.integral_pressure_eq_zero
    (h : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar) :
    ∫ x in Ω, pBar x = 0 :=
  h.2.2.2.2.2.2

/-- Operator form of the momentum eigenvalue equation:
`ℒ(U) uBar + (-grad pBar) = lam • uBar` iff `lam • uBar - ℒ(U) uBar + grad pBar = 0`. -/
theorem spectral_momentum_operator_form_iff (Re : ℝ)
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℂ) (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (pBar : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    complexLinearizedOperator Re U uBar x + (-complexSpatialGrad pBar x) = lam • uBar x ↔
      lam • uBar x - complexLinearizedOperator Re U uBar x + complexSpatialGrad pBar x = 0 := by
  constructor <;> intro h
  · rw [← h]; abel
  · calc complexLinearizedOperator Re U uBar x + (-complexSpatialGrad pBar x)
        = lam • uBar x -
            (lam • uBar x - complexLinearizedOperator Re U uBar x + complexSpatialGrad pBar x) := by
            abel
      _ = lam • uBar x - 0 := by rw [h]
      _ = lam • uBar x := sub_zero _

/-- **Complex-conjugate symmetry of the linearized Navier–Stokes spectrum.** -/
theorem IsLinearizedSpectralEigenpair.conj
    (hspec : IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar)
    (hU : ∀ x ∈ Ω, DifferentiableAt ℝ U x)
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 uBar x)
    (hp : ∀ x ∈ Ω, DifferentiableAt ℝ pBar x) :
    IsLinearizedSpectralEigenpair Re Ω Γ U (star lam)
      (fun x ↦ vecConj (uBar x)) (fun x ↦ star (pBar x)) := by
  refine ⟨hspec.re_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hne⟩ := hspec.nontrivial
    exact ⟨x, hx, fun h0 ↦ hne (vecConj_eq_zero_iff (uBar x) |>.mp h0)⟩
  · intro x hx
    have hmom := congrArg vecConj (hspec.momentum hx)
    rw [vecConj_add, vecConj_sub, vecConj_smul_complex, vecConj_zero,
      vecConj_complexLinearizedOperator Re (hU x hx) (hu x hx),
      vecConj_complexSpatialGrad (hp x hx)] at hmom
    exact hmom
  · intro x hx
    rw [← conj_complexSpatialDiv ((hu x hx).differentiableAt (by norm_num)),
      hspec.incompressible hx, star_zero]
  · intro x hx
    dsimp only
    rw [hspec.boundary hx, vecConj_zero]
  · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hspec.integrableOn_pressure
  · have hclm : ∫ x in Ω, star (pBar x) = star (∫ x in Ω, pBar x) :=
      Complex.conjCLE.integral_comp_comm pBar
    rw [hclm, hspec.integral_pressure_eq_zero, star_zero]

end SpectralEigenpair

end ComplexVectorCalculus

/-! ### Normal-Mode Ansatz Equivalence and Temporal Stability Trichotomy -/

section NormalModes

variable {d : ℕ}

/-- Normal-mode velocity perturbation `u'(t, x) = exp(lam * t) • uBar(x)`. -/
@[expose] def normalModeVel (lam : ℂ) (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  Complex.exp (lam * (q.1 : ℂ)) • uBar q.2

/-- Normal-mode pressure perturbation `p'(t, x) = exp(lam * t) * pBar(x)`. -/
@[expose] def normalModePress (lam : ℂ) (pBar : EuclideanSpace ℝ (Fin d) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (lam * (q.1 : ℂ)) * pBar q.2

theorem normalModeVel_def (lam : ℂ) (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    normalModeVel lam uBar q = Complex.exp (lam * (q.1 : ℂ)) • uBar q.2 := rfl

theorem normalModePress_def (lam : ℂ) (pBar : EuclideanSpace ℝ (Fin d) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    normalModePress lam pBar q = Complex.exp (lam * (q.1 : ℂ)) * pBar q.2 := rfl

@[simp, grind =]
theorem normalModeVel_apply (lam : ℂ) (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalModeVel lam uBar (t, x) = Complex.exp (lam * (t : ℂ)) • uBar x := rfl

@[simp, grind =]
theorem normalModePress_apply (lam : ℂ) (pBar : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalModePress lam pBar (t, x) = Complex.exp (lam * (t : ℂ)) * pBar x := rfl

/-- Temporal derivative of a normal-mode velocity perturbation:
`∂_t (exp(lam * t) • uBar(x)) = exp(lam * t) • (lam • uBar(x))`. -/
theorem timeDerivVec_normalModeVel (lam : ℂ)
    (uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeDerivVec (normalModeVel lam uBar) t x =
      Complex.exp (lam * (t : ℂ)) • (lam • uBar x) := by
  rw [timeDerivVec_apply]
  have hexp_c : HasDerivAt (fun z : ℂ ↦ Complex.exp (lam * z))
      (Complex.exp (lam * (t : ℂ)) * lam) (t : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ ↦ lam * z) lam (t : ℂ) := by
      simpa only [mul_one] using (hasDerivAt_id' (t : ℂ)).const_mul lam
    exact hmul.cexp
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)))
      (Complex.exp (lam * (t : ℂ)) * lam) t :=
    hexp_c.comp_ofReal
  let L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ c • uBar x
        map_add' := fun a b ↦ add_smul a b (uBar x)
        map_smul' := fun r a ↦ by
          change (r • a) • uBar x = r • (a • uBar x)
          rw [Complex.real_smul, mul_smul]; rfl }
  have hsmul : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) • uBar x)
      ((Complex.exp (lam * (t : ℂ)) * lam) • uBar x) t :=
    L.hasFDerivAt.comp_hasDerivAt t hexp
  simpa only [normalModeVel_apply, mul_smul] using hsmul.deriv

/-- **Normal-mode ansatz equivalence.** -/
theorem normalMode_solves_linearized_iff (Re : ℝ) {Ω Γ : Set (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (lam : ℂ) {uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    {pBar : EuclideanSpace ℝ (Fin d) → ℂ}
    (hU : ∀ x ∈ Ω, DifferentiableAt ℝ U x)
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 uBar x)
    (hp : ∀ x ∈ Ω, DifferentiableAt ℝ pBar x) :
    (0 < Re ∧ ∀ t > (0 : ℝ),
      (∃ x ∈ Ω, normalModeVel lam uBar (t, x) ≠ 0) ∧
      (∀ x ∈ Ω, timeDerivVec (normalModeVel lam uBar) t x -
          complexLinearizedOperator Re U (fun y ↦ normalModeVel lam uBar (t, y)) x +
          complexSpatialGrad (fun y ↦ normalModePress lam pBar (t, y)) x = 0) ∧
      (∀ x ∈ Ω, complexSpatialDiv (fun y ↦ normalModeVel lam uBar (t, y)) x = 0) ∧
      (∀ x ∈ Γ, normalModeVel lam uBar (t, x) = 0) ∧
      IntegrableOn (fun y ↦ normalModePress lam pBar (t, y)) Ω volume ∧
      (∫ x in Ω, normalModePress lam pBar (t, x) = 0)) ↔
    IsLinearizedSpectralEigenpair Re Ω Γ U lam uBar pBar := by
  have hfactor_mom : ∀ t : ℝ, ∀ x ∈ Ω,
      timeDerivVec (normalModeVel lam uBar) t x -
        complexLinearizedOperator Re U (fun y ↦ normalModeVel lam uBar (t, y)) x +
        complexSpatialGrad (fun y ↦ normalModePress lam pBar (t, y)) x =
      Complex.exp (lam * (t : ℂ)) •
        (lam • uBar x - complexLinearizedOperator Re U uBar x + complexSpatialGrad pBar x) := by
    intro t x hx
    rw [timeDerivVec_normalModeVel,
      show (fun y ↦ normalModeVel lam uBar (t, y)) =
        fun y ↦ Complex.exp (lam * (t : ℂ)) • uBar y from rfl,
      show (fun y ↦ normalModePress lam pBar (t, y)) =
        fun y ↦ Complex.exp (lam * (t : ℂ)) * pBar y from rfl,
      complexLinearizedOperator_const_smul Re (Complex.exp (lam * (t : ℂ))) (hU x hx) (hu x hx),
      complexSpatialGrad_const_mul (Complex.exp (lam * (t : ℂ))) (hp x hx), smul_add, smul_sub]
  have hfactor_div : ∀ t : ℝ, ∀ x ∈ Ω,
      complexSpatialDiv (fun y ↦ normalModeVel lam uBar (t, y)) x =
        Complex.exp (lam * (t : ℂ)) * complexSpatialDiv uBar x := fun t x hx ↦
    complexSpatialDiv_const_smul (Complex.exp (lam * (t : ℂ)))
      ((hu x hx).differentiableAt (by norm_num))
  have hfactor_int : ∀ t : ℝ,
      ∫ x in Ω, normalModePress lam pBar (t, x) =
        Complex.exp (lam * (t : ℂ)) * ∫ x in Ω, pBar x := fun t ↦
    MeasureTheory.integral_const_mul (Complex.exp (lam * (t : ℂ))) pBar
  constructor
  · intro ⟨hRe, h⟩
    obtain ⟨hne, hmom, hdiv, hbdy, hpint, hint⟩ := h 1 zero_lt_one
    have hexp : Complex.exp (lam * (1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨hRe, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx, hxne⟩ := hne
      exact ⟨x, hx, fun h0 ↦ hxne (by simp [normalModeVel_apply, h0])⟩
    · intro x hx
      have h1 := hmom x hx
      rw [hfactor_mom 1 x hx, smul_eq_zero] at h1
      exact h1.resolve_left hexp
    · intro x hx
      have h1 := hdiv x hx
      rw [hfactor_div 1 x hx, mul_eq_zero] at h1
      exact h1.resolve_left hexp
    · intro x hx
      have h1 := hbdy x hx
      rw [normalModeVel_apply, smul_eq_zero] at h1
      exact h1.resolve_left hexp
    · simpa only [IntegrableOn, normalModePress_apply, Complex.ofReal_one,
        inv_mul_cancel_left₀ hexp] using hpint.const_mul (Complex.exp (lam * (1 : ℂ)))⁻¹
    · rw [hfactor_int 1, mul_eq_zero] at hint
      exact hint.resolve_left hexp
  · intro hspec
    refine ⟨hspec.re_pos, fun t _ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨x, hx, hxne⟩ := hspec.nontrivial
      exact ⟨x, hx, by
        rw [normalModeVel_apply]
        exact smul_ne_zero (Complex.exp_ne_zero _) hxne⟩
    · intro x hx; rw [hfactor_mom t x hx, hspec.momentum hx, smul_zero]
    · intro x hx; rw [hfactor_div t x hx, hspec.incompressible hx, mul_zero]
    · intro x hx; rw [normalModeVel_apply, hspec.boundary hx, smul_zero]
    · exact hspec.integrableOn_pressure.const_mul (Complex.exp (lam * (t : ℂ)))
    · rw [hfactor_int t, hspec.integral_pressure_eq_zero, mul_zero]

/-- Exact modulus identity for the normal-mode temporal factor:
`‖Complex.exp (lam * t) • v‖ = Real.exp (lam.re * t) * ‖v‖`. -/
theorem norm_exp_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ℂ) (t : ℝ) (v : E) :
    ‖Complex.exp (lam * (t : ℂ)) • v‖ = Real.exp (lam.re * t) * ‖v‖ := by
  rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- **Exponential decay (linear stability) of modes with `lam.re < 0`.** -/
theorem tendsto_norm_exp_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : ℂ} (hre : lam.re < 0) (v : E) :
    Tendsto (fun t : ℝ ↦ ‖Complex.exp (lam * (t : ℂ)) • v‖) atTop (𝓝 0) := by
  simp_rw [norm_exp_smul_eq]
  have hmul : Tendsto (fun t : ℝ ↦ lam.re * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hre tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (lam.re * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  simpa only [zero_mul] using hexp.mul_const ‖v‖

/-- **Exponential growth (linear instability) of nonzero modes with `lam.re > 0`.** -/
theorem tendsto_norm_exp_smul_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : ℂ} (hre : 0 < lam.re) {v : E} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖Complex.exp (lam * (t : ℂ)) • v‖) atTop atTop := by
  simp_rw [norm_exp_smul_eq]
  have hmul : Tendsto (fun t : ℝ ↦ lam.re * t) atTop atTop :=
    Tendsto.const_mul_atTop hre tendsto_id
  exact Tendsto.atTop_mul_const (norm_pos_iff.mpr hv) (Real.tendsto_exp_atTop.comp hmul)

/-- **Neutral stability of modes on the imaginary axis `lam.re = 0`.** -/
theorem norm_exp_smul_eq_of_re_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : ℂ} (hre : lam.re = 0) (v : E) (t : ℝ) :
    ‖Complex.exp (lam * (t : ℂ)) • v‖ = ‖v‖ := by
  rw [norm_exp_smul_eq, hre, zero_mul, Real.exp_zero, one_mul]

end NormalModes

/-! ### Planar Couette Shear Flow on `EuclideanSpace ℝ (Fin 2)` -/

section CouetteShear2D

private lemma partialDeriv_coord_fin2 (k j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv k (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x = if j = k then 1 else 0 := by
  have h := partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) k x
  change partialDeriv k (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x =
    (EuclideanSpace.single k (1 : ℝ)) j at h
  rw [h]; simp [PiLp.single_apply]

/-- Planar 2D Couette shear velocity `U(x) = (x₁, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def couetteShear2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x 1 • EuclideanSpace.single 0 1

theorem couetteShear2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    couetteShear2D x = x 1 • EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem couetteShear2D_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    couetteShear2D x i = if i = 0 then x 1 else 0 := by fin_cases i <;> simp [couetteShear2D]

private def couetteShear2DCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1)

private lemma couetteShear2D_eq_clm : couetteShear2D = ⇑couetteShear2DCLM := by ext x i; rfl

/-- Exact steady Navier–Stokes flow in conservative form: `couetteShear2D` is divergence-free,
harmonic (`Δ U = 0`), and satisfies `div (U ⊗ U) = 0` everywhere on `ℝ²`. -/
theorem divOuterProd_couetteShear2D_self (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv couetteShear2D x = 0 ∧
      divOuterProd couetteShear2D couetteShear2D x = 0 ∧
      Δ couetteShear2D x = 0 := by
  have hdiv : spatialDiv couetteShear2D x = 0 := by
    rw [spatialDiv_apply, Fin.sum_univ_two]
    simp [partialDeriv_coord_fin2]
  have hconv : divOuterProd couetteShear2D couetteShear2D x = 0 := by
    ext i
    rw [divOuterProd_apply, Fin.sum_univ_two, PiLp.zero_apply]
    fin_cases i
    · change partialDeriv 0 (fun y ↦ couetteShear2D y 0 * couetteShear2D y 0) x +
          partialDeriv 1 (fun y ↦ couetteShear2D y 0 * couetteShear2D y 1) x = 0
      have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShear2D y 0 * couetteShear2D y 0) =
          fun y ↦ y 1 * y 1 := by ext y; simp
      have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShear2D y 0 * couetteShear2D y 1) =
          fun _ ↦ (0 : ℝ) := by ext y; simp
      have hp1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
      rw [h0, h1, partialDeriv_fun_mul 0 hp1 hp1, partialDeriv_coord_fin2, partialDeriv_const]
      norm_num
    · change partialDeriv 0 (fun y ↦ couetteShear2D y 1 * couetteShear2D y 0) x +
          partialDeriv 1 (fun y ↦ couetteShear2D y 1 * couetteShear2D y 1) x = 0
      have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShear2D y 1 * couetteShear2D y 0) =
          fun _ ↦ (0 : ℝ) := by ext y; simp
      have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShear2D y 1 * couetteShear2D y 1) =
          fun _ ↦ (0 : ℝ) := by ext y; simp
      rw [h0, h1, partialDeriv_const, partialDeriv_const, add_zero]
  have hlap : Δ couetteShear2D x = 0 := by
    rw [couetteShear2D_eq_clm, TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ (⇑couetteShear2DCLM) = fun _ ↦ couetteShear2DCLM :=
      funext fun _ ↦ couetteShear2DCLM.fderiv
    rw [hf1, fderiv_const_apply, map_zero]
  exact ⟨hdiv, hconv, hlap⟩

/-- Non-self-adjointness of conservative linearized convection for 2D Couette shear on `[0, 1]²`:
for `U(x) = (x₁, 0)` and constant solenoidal fields `u(x) = (0, 1)`, `v(x) = (1, 0)`,
`∫_{[0, 1]²} ⟪divLinearizedConvection U u, v⟫ = 1 ≠ 0` whereas
`∫_{[0, 1]²} ⟪u, divLinearizedConvection U v⟫ = 0`. -/
theorem divLinearizedConvection_couetteShear2D_not_selfAdjoint :
    let a : EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 1 1
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    (∫ x in euclideanBox a b, ⟪divLinearizedConvection couetteShear2D u x, v x⟫_ℝ) = 1 ∧
      (∫ x in euclideanBox a b, ⟪u x, divLinearizedConvection couetteShear2D v x⟫_ℝ) = 0 ∧
      (∫ x in euclideanBox a b, ⟪divLinearizedConvection couetteShear2D u x, v x⟫_ℝ) ≠
        ∫ x in euclideanBox a b, ⟪u x, divLinearizedConvection couetteShear2D v x⟫_ℝ := by
  intro a b u v
  have hU_diff : ∀ x, DifferentiableAt ℝ couetteShear2D x := fun x ↦ by
    rw [couetteShear2D_eq_clm]; exact couetteShear2DCLM.differentiableAt
  have hu_diff : ∀ x, DifferentiableAt ℝ u x := fun _ ↦ differentiableAt_const _
  have hv_diff : ∀ x, DifferentiableAt ℝ v x := fun _ ↦ differentiableAt_const _
  have hdiv_u : ∀ x, spatialDiv u x = 0 := fun x ↦ spatialDiv_const _ x
  have hdiv_v : ∀ x, spatialDiv v x = 0 := fun x ↦ spatialDiv_const _ x
  have hpw1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪divLinearizedConvection couetteShear2D u x, v x⟫_ℝ = 1 := by
    intro x
    have hU_div : spatialDiv couetteShear2D x = 0 := (divOuterProd_couetteShear2D_self x).1
    rw [divLinearizedConvection_eq_linearizedConvection (hU_diff x) (hu_diff x) hU_div (hdiv_u x),
      linearizedConvection_apply, directionalConvection_const_right, zero_add,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, v, PiLp.single_apply, Fin.isValue,
      ite_true, Fin.one_eq_zero_iff]
    rw [directionalConvection_coord_apply (hU_diff x) 0, Fin.sum_univ_two]
    have hU0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShear2D y 0) = fun y ↦ y 1 := by
      ext y; simp
    rw [hU0, partialDeriv_coord_fin2, partialDeriv_coord_fin2]
    simp [u]
  have hpw2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪u x, divLinearizedConvection couetteShear2D v x⟫_ℝ = 0 := by
    intro x
    have hU_div : spatialDiv couetteShear2D x = 0 := (divOuterProd_couetteShear2D_self x).1
    rw [divLinearizedConvection_eq_linearizedConvection (hU_diff x) (hv_diff x) hU_div (hdiv_v x),
      linearizedConvection_apply, directionalConvection_const_right, zero_add]
    have hdir : directionalConvection v couetteShear2D x = 0 := by
      ext i
      rw [directionalConvection_coord_apply (hU_diff x) i, Fin.sum_univ_two, PiLp.zero_apply]
      fin_cases i
      · change v x 0 * partialDeriv 0 (fun y ↦ couetteShear2D y 0) x +
            v x 1 * partialDeriv 1 (fun y ↦ couetteShear2D y 0) x = 0
        have hU0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShear2D y 0) = fun y ↦ y 1 := by
          ext y; simp
        rw [hU0, partialDeriv_coord_fin2, partialDeriv_coord_fin2]; simp [v]
      · change v x 0 * partialDeriv 0 (fun y ↦ couetteShear2D y 1) x +
            v x 1 * partialDeriv 1 (fun y ↦ couetteShear2D y 1) x = 0
        have hU1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShear2D y 1) = fun _ ↦ (0 : ℝ) := by
          ext y; simp
        rw [hU1, partialDeriv_const, partialDeriv_const]; simp
    rw [hdir, inner_zero_right]
  have hvol : volume.real (euclideanBox a b) = 1 := by
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    have hbox : euclideanBox a b = e ⁻¹' Set.Icc (e a) (e b) := by
      ext x; simp only [mem_euclideanBox_iff, mem_preimage, mem_Icc, Pi.le_def, forall_and]; rfl
    have heq : volume (euclideanBox a b) = volume (Set.Icc (e a) (e b)) := by
      rw [hbox]
      exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        isClosed_Icc.measurableSet.nullMeasurableSet
    rw [measureReal_def, heq, Real.volume_Icc_pi, Fin.prod_univ_two]
    simp [e, a, b]
  have hint1 :
      (∫ x in euclideanBox a b, ⟪divLinearizedConvection couetteShear2D u x, v x⟫_ℝ) = 1 := by
    rw [setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet (fun x _ ↦ hpw1 x),
      setIntegral_const, smul_eq_mul, mul_one, hvol]
  have hint2 :
      (∫ x in euclideanBox a b, ⟪u x, divLinearizedConvection couetteShear2D v x⟫_ℝ) = 0 := by
    rw [setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet (fun x _ ↦ hpw2 x),
      integral_zero]
  exact ⟨hint1, hint2, by rw [hint1, hint2]; norm_num⟩

-- The zero velocity mode is excluded from `IsLinearizedSpectralEigenpair` for every `lam : ℂ`.
example {d : ℕ} (Re : ℝ) (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℂ) :
    ¬ IsLinearizedSpectralEigenpair Re Ω Γ U lam 0 0 := fun h ↦ by
  obtain ⟨_, _, hne⟩ := h.nontrivial
  exact hne rfl

-- Non-vacuity of `IsLinearizedSpectralEigenpair`: the neutral Couette mode
-- `ofRealVec ∘ couetteShear2D` on `Ω = Set.univ` with boundary `Γ = {x | x 1 = 0}` and `Re = 1`.
example :
    IsLinearizedSpectralEigenpair 1 Set.univ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}
      couetteShear2D 0 (fun x ↦ ofRealVec (couetteShear2D x)) 0 := by
  let uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun x ↦ ofRealVec (couetteShear2D x)
  let uBarCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  have hu_clm : uBar = ⇑uBarCLM := by
    ext x i
    fin_cases i <;> simp [uBar, uBarCLM, ofRealVec_apply, couetteShear2D_apply]
  have hU_diff : ∀ x, DifferentiableAt ℝ couetteShear2D x := fun x ↦ by
    rw [couetteShear2D_eq_clm]; exact couetteShear2DCLM.differentiableAt
  have hu_cd : ∀ x, ContDiffAt ℝ 2 uBar x := fun x ↦ by
    rw [hu_clm]; exact uBarCLM.contDiff.contDiffAt
  have hre_u : (fun y ↦ vecRe (uBar y)) = couetteShear2D := by
    ext y i; simp [uBar, vecRe_apply, ofRealVec_apply]
  have him_u : (fun y ↦ vecIm (uBar y)) = 0 := by
    ext y i; simp [uBar, vecIm_apply, ofRealVec_apply]
  refine ⟨one_pos, ?_, ?_, ?_, ?_, integrableOn_zero, integral_zero _ _⟩
  · refine ⟨EuclideanSpace.single 1 1, mem_univ _, ?_⟩
    intro h0
    have h0' := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h0
    simp [ofRealVec_apply, couetteShear2D_apply] at h0'
  · intro x _
    have hop_re : vecRe (complexLinearizedOperator 1 couetteShear2D uBar x) = 0 := by
      rw [vecRe_complexLinearizedOperator 1 (hU_diff x) (hu_cd x), hre_u,
        linearizedOperatorReal_apply]
      obtain ⟨_, hconv, hlap⟩ := divOuterProd_couetteShear2D_self x
      simp [hconv, hlap]
    have hop_im : vecIm (complexLinearizedOperator 1 couetteShear2D uBar x) = 0 := by
      rw [vecIm_complexLinearizedOperator 1 (hU_diff x) (hu_cd x), him_u,
        linearizedOperatorReal_apply]
      have hlap0 : Δ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        change TauCeti.traceL (fderiv ℝ (fderiv ℝ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))) x) = 0
        simp
      simp [hlap0]
    have hop : complexLinearizedOperator 1 couetteShear2D uBar x = 0 := by
      rw [← ofRealVec_vecRe_add_I_smul_vecIm (complexLinearizedOperator 1 couetteShear2D uBar x),
        hop_re, hop_im]
      simp
    have hgrad0 : complexSpatialGrad (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by
      ext i
      simp [complexSpatialGrad_apply, partialDeriv_zero]
    change (0 : ℂ) • uBar x - complexLinearizedOperator 1 couetteShear2D uBar x +
      complexSpatialGrad (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0
    rw [zero_smul, hop, hgrad0, sub_zero, add_zero]
  · intro x _
    apply Complex.ext
    · rw [re_complexSpatialDiv ((hu_cd x).differentiableAt (by norm_num)), hre_u]
      exact (divOuterProd_couetteShear2D_self x).1
    · rw [im_complexSpatialDiv ((hu_cd x).differentiableAt (by norm_num)), him_u]
      exact spatialDiv_zero x
  · intro x hx
    ext i
    fin_cases i
    · simpa [ofRealVec_apply, couetteShear2D_apply] using hx
    · simp [ofRealVec_apply, couetteShear2D_apply]

end CouetteShear2D

end PaperLib.Analysis.PDE
