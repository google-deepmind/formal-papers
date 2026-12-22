/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.DivCurlLiouville
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.LpDecay
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# Three-Dimensional Helmholtz–Hodge Decomposition, Coulomb Potential, and Biot–Savart Recovery

Classical three-dimensional vector calculus on `Vec3 = EuclideanSpace ℝ (Fin 3)`, the canonical
3D Coulomb (Newtonian) potential `G₃ ⋆ f`, Poisson uniqueness under decay at infinity, translation
invariance, harmonic $L^q$ (`1 ≤ q < ∞`) Liouville vanishing, the Helmholtz–Hodge decomposition and
its exact sign characterization for compactly supported $C^2$ and $C^3$ vector fields, and
Biot–Savart recovery for both compactly supported and $L^q$ solenoidal velocity fields with
compactly supported vorticity, together with their iterated versions and non-vacuity witnesses,
established under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.spatialDiv_eq_pointwiseDiv`,
  `PaperLib.PDE.spatialConvection_eq_directionalConvection`: bridges to coordinate-free
  `TauCeti.PDE` operators.
* `PaperLib.PDE.spatialDiv_translate`, `PaperLib.PDE.vecCurl_translate`,
  `PaperLib.PDE.spatialDiv_gradient_eq_laplacian`, `PaperLib.PDE.spatialDiv_vecCurl_eq_zero`,
  `PaperLib.PDE.vecCurl_gradient_eq_zero`, `PaperLib.PDE.laplacian_eq_neg_vecCurl_vecCurl`,
  `PaperLib.PDE.laplacian_vecCurl`, `PaperLib.PDE.integral_inner_vecCurl_eq`: 3D vector calculus
  translation invariance, identities, and formal self-adjointness of curl.
* `PaperLib.PDE.deriv_spatialDiv_eq_spatialDiv_deriv`,
  `PaperLib.PDE.deriv_vecCurl_eq_vecCurl_deriv`,
  `PaperLib.PDE.deriv_gradient_eq_gradient_deriv`: temporal-spatial commutation via Schwarz
  symmetry.
* `PaperLib.PDE.coulombPotential3D`, `PaperLib.PDE.eq_coulombPotential3D_of_laplacian_eq_neg`,
  `PaperLib.PDE.coulombPotential3D_translate`: canonical 3D Coulomb potential $G_3 \star f$, with
  linearity, translation invariance, regularity, Poisson equation and uniqueness under decay at
  infinity, decay at infinity and $O(\|x\|^{-2})$ derivative decay, and commutation with
  directional derivatives, gradient, divergence, and curl.
* `PaperLib.PDE.eq_zero_of_laplacian_eq_zero_of_memLp`,
  `PaperLib.PDE.vec_eq_zero_of_laplacian_eq_zero_of_memLp`,
  `PaperLib.PDE.vec_eq_zero_of_laplacian_eq_zero_of_tendsto_cocompact`: harmonic Liouville
  vanishing in $L^q$ ($1 \le q < \infty$) and under decay at infinity.
* `PaperLib.PDE.helmholtzScalarPotential`, `PaperLib.PDE.helmholtzVectorPotential`,
  `PaperLib.PDE.biotSavartOp`, `PaperLib.PDE.iteratedVecCurl`,
  `PaperLib.PDE.iteratedBiotSavartOp`, `PaperLib.PDE.biotSavartOp_translate`,
  `PaperLib.PDE.iteratedVecCurl_translate`, `PaperLib.PDE.iteratedBiotSavartOp_translate`:
  Helmholtz potentials, Biot–Savart operator, iterates, and translation invariance.
* `PaperLib.PDE.helmholtz_decomposition_three`,
  `PaperLib.PDE.helmholtzScalarPotential_gradient_eq_neg`,
  `PaperLib.PDE.forall_eq_pos_grad_add_curl_iff`,
  `PaperLib.PDE.exists_ne_pos_grad_add_curl_of_spatialDiv_ne_zero`: Helmholtz–Hodge decomposition
  $F = -\nabla \Phi + \mathrm{curl}\,A$ for $F \in C^2_c(\mathbb{R}^3; \mathbb{R}^3)$ and its
  sign characterization.
* `PaperLib.PDE.biotSavartOp_vecCurl_eq_self_of_hasCompactSupport`,
  `PaperLib.PDE.sub_biotSavartOp_vecCurl_eq_zero_of_memLp`,
  `PaperLib.PDE.biotSavartOp_vecCurl_eq_self_of_memLp`: solenoidal Biot–Savart recovery for
  compactly supported $C^2$ fields and $L^q$ ($1 \le q < \infty$) $C^3$ fields with compactly
  supported vorticity.
* `PaperLib.PDE.iteratedBiotSavartOp_iteratedVecCurl_eq_self`,
  `PaperLib.PDE.iteratedBiotSavartOp_iteratedVecCurl_eq_self_of_memLp`,
  `PaperLib.PDE.iteratedBiotSavartOp_succ_iteratedVecCurl_eq_biotSavartOp`,
  `PaperLib.PDE.exists_ne_biotSavartOp_of_vecCurl_ne`: iterated Biot–Savart recovery and
  shift/curl-difference criteria.
* `PaperLib.PDE.exists_nontrivial_coulombPotential3D`,
  `PaperLib.PDE.exists_nontrivial_biotSavartOp`: non-vacuity witnesses via a smooth bump function.

## References

* C. Amrouche, C. Bernardi, M. Dauge, and V. Girault, *Vector potentials in three-dimensional
  non-smooth domains*, Math. Methods Appl. Sci. **21** (1998), no. 9, 823–864.
  DOI: `10.1002/(sici)1099-1476(199806)21:9<823::aid-mma976>3.0.co;2-b`.
* A. Linke, *On the role of the Helmholtz decomposition in mixed methods for incompressible flows
  and a new variational crime*, Comput. Methods Appl. Mech. Engrg. **268** (2013), 782–800.
  DOI: `10.1016/j.cma.2013.10.011`.
* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier-Stokes Equations*, Springer
  Series in Computational Mathematics, Springer, 1986. ISBN: `9783642648885`,
  DOI: `10.1007/978-3-642-61623-5`.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer Tracts in Natural Philosophy, Springer, 1994. ISBN: `9781475738681`,
  DOI: `10.1007/978-1-4757-3866-7`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  MeasureTheory Metric Set TauCeti.PDE TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient Laplacian RealInnerProductSpace Topology

/-! ### Bridges to coordinate-free `TauCeti.PDE` operators -/

section Bridges

private lemma fderiv_coord_eq_proj_fderiv {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) (i : Fin 3) (v : Vec3) :
    fderiv ℝ (fun y ↦ w y i) x v = fderiv ℝ w x v i := by
  have hcomp := ((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  have hfn : (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ w) = fun y ↦ w y i := rfl
  rw [hfn] at hcomp
  exact congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L v) hcomp

/-- For a vector field $w : \mathbb{R}^3 \to \mathbb{R}^3$ Fréchet differentiable at $x$, the
coordinate-sum spatial divergence `IncompressibleNavierStokes.spatialDiv` agrees with the
coordinate-free trace divergence `TauCeti.PDE.pointwiseDiv`. -/
theorem spatialDiv_eq_pointwiseDiv {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x) :
    spatialDiv w x = pointwiseDiv w x := by
  let b := basisFun (Fin 3) ℝ
  rw [spatialDiv_apply, pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner (fderiv ℝ w x : Vec3 →ₗ[ℝ] Vec3) b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : b i = single i (1 : ℝ) := by simp [b]
  rw [fderiv_coord_eq_proj_fderiv hw i (single i 1), hbi]
  simp [PiLp.inner_apply]

/-- For a vector field $b : \mathbb{R}^3 \to \mathbb{R}^3$ Fréchet differentiable at $x$ and any
$a : \mathbb{R}^3 \to \mathbb{R}^3$, `IncompressibleNavierStokes.spatialConvection` agrees with
the coordinate-free directional derivative `TauCeti.PDE.directionalConvection`. -/
theorem spatialConvection_eq_directionalConvection {a b : Vec3 → Vec3} {x : Vec3}
    (hb : DifferentiableAt ℝ b x) :
    spatialConvection a b x = directionalConvection a b x := by
  ext i
  rw [spatialConvection_apply, directionalConvection_apply, real_inner_comm,
    inner_gradient_left, fderiv_coord_eq_proj_fderiv hb i (a x)]

end Bridges

/-! ### 3D vector calculus algebraic and differential identities -/

section VectorCalculus

private lemma differentiableAt_coord {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ w y i) x :=
  ((proj i : Vec3 →L[ℝ] ℝ).differentiableAt).comp x hw

private lemma fderiv_coord_smul (c : ℝ) (w : Vec3 → Vec3) (i : Fin 3) (x v : Vec3) :
    fderiv ℝ (fun y ↦ (c • w) y i) x v = c * fderiv ℝ (fun y ↦ w y i) x v := by
  have hfn : (fun y ↦ (c • w) y i) = c • (fun y ↦ w y i) := rfl
  rw [hfn]
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ (fun y ↦ w y i) x
    · rw [fderiv_const_smul hd]; rfl
    · have hnd : ¬ DifferentiableAt ℝ (c • fun y ↦ w y i) x := fun h ↦ hd <| by
        simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]; simp

/-- The zero vector field has vanishing spatial divergence everywhere. -/
theorem spatialDiv_zero (x : Vec3) : spatialDiv (0 : Vec3 → Vec3) x = 0 := by
  rw [spatialDiv_apply]; simp

/-- Every constant vector field has vanishing spatial divergence everywhere. -/
theorem spatialDiv_const (c x : Vec3) : spatialDiv (fun _ : Vec3 ↦ c) x = 0 := by
  rw [spatialDiv_apply]; simp

/-- Negating a vector field negates its spatial divergence. -/
theorem spatialDiv_neg (w : Vec3 → Vec3) (x : Vec3) : spatialDiv (-w) x = -spatialDiv w x := by
  rw [spatialDiv_apply, spatialDiv_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (-w) y i) = -(fun y ↦ w y i) from rfl, fderiv_neg]; rfl

/-- Scaling a vector field by a real constant scales its spatial divergence. -/
theorem spatialDiv_smul (c : ℝ) (w : Vec3 → Vec3) (x : Vec3) :
    spatialDiv (c • w) x = c * spatialDiv w x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ fderiv_coord_smul c w i x (single i 1)

/-- Additivity of `spatialDiv` for vector fields differentiable at $x$. -/
theorem spatialDiv_add {u v : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (u + v) x = spatialDiv u x + spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (u + v) y i) = (fun y ↦ u y i) + (fun y ↦ v y i) from rfl,
    fderiv_add (differentiableAt_coord hu i) (differentiableAt_coord hv i)]; rfl

/-- Subtractivity of `spatialDiv` for vector fields differentiable at $x$. -/
theorem spatialDiv_sub {u v : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (u - v) x = spatialDiv u x - spatialDiv v x := by
  rw [sub_eq_add_neg, spatialDiv_add hu hv.neg, spatialDiv_neg, ← sub_eq_add_neg]

/-- The zero vector field has vanishing curl everywhere. -/
theorem vecCurl_zero (x : Vec3) : vecCurl (0 : Vec3 → Vec3) x = 0 := by
  ext m; rw [vecCurl_apply]; simp

/-- Every constant vector field has vanishing curl everywhere. -/
theorem vecCurl_const (c x : Vec3) : vecCurl (fun _ : Vec3 ↦ c) x = 0 := by
  ext m; rw [vecCurl_apply]; simp

/-- Negating a vector field negates its curl. -/
theorem vecCurl_neg (w : Vec3 → Vec3) (x : Vec3) : vecCurl (-w) x = -vecCurl w x := by
  ext m
  rw [vecCurl_apply, PiLp.neg_apply, vecCurl_apply,
    show (fun y ↦ (-w) y (curlIndexPair m).2) = -(fun y ↦ w y (curlIndexPair m).2) from rfl,
    show (fun y ↦ (-w) y (curlIndexPair m).1) = -(fun y ↦ w y (curlIndexPair m).1) from rfl,
    fderiv_neg, fderiv_neg, neg_apply, neg_apply]
  ring

/-- Scaling a vector field by a real constant scales its curl. -/
theorem vecCurl_smul (c : ℝ) (w : Vec3 → Vec3) (x : Vec3) :
    vecCurl (c • w) x = c • vecCurl w x := by
  ext m
  rw [vecCurl_apply, PiLp.smul_apply, smul_eq_mul, vecCurl_apply,
    fderiv_coord_smul c w _ x _, fderiv_coord_smul c w _ x _]
  ring

/-- Additivity of `vecCurl` for vector fields differentiable at $x$. -/
theorem vecCurl_add {u v : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecCurl (u + v) x = vecCurl u x + vecCurl v x := by
  ext m
  rw [vecCurl_apply, PiLp.add_apply, vecCurl_apply, vecCurl_apply,
    show (fun y ↦ (u + v) y (curlIndexPair m).2) =
      (fun y ↦ u y (curlIndexPair m).2) + (fun y ↦ v y (curlIndexPair m).2) from rfl,
    show (fun y ↦ (u + v) y (curlIndexPair m).1) =
      (fun y ↦ u y (curlIndexPair m).1) + (fun y ↦ v y (curlIndexPair m).1) from rfl,
    fderiv_add (differentiableAt_coord hu _) (differentiableAt_coord hv _),
    fderiv_add (differentiableAt_coord hu _) (differentiableAt_coord hv _)]
  simp only [add_apply]; ring

/-- Subtractivity of `vecCurl` for vector fields differentiable at $x$. -/
theorem vecCurl_sub {u v : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecCurl (u - v) x = vecCurl u x - vecCurl v x := by
  rw [sub_eq_add_neg, vecCurl_add hu hv.neg, vecCurl_neg, ← sub_eq_add_neg]

/-- Translation invariance of `spatialDiv`. -/
theorem spatialDiv_translate (w : Vec3 → Vec3) (a x : Vec3) :
    spatialDiv (fun y ↦ w (y + a)) x = spatialDiv w (x + a) := by
  rw [spatialDiv_apply, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_comp_add_right (f := fun z ↦ w z i) a]

/-- Translation invariance of `vecCurl`. -/
theorem vecCurl_translate (w : Vec3 → Vec3) (a x : Vec3) :
    vecCurl (fun y ↦ w (y + a)) x = vecCurl w (x + a) := by
  ext m
  rw [vecCurl_apply, vecCurl_apply,
    fderiv_comp_add_right (f := fun z ↦ w z (curlIndexPair m).2) a,
    fderiv_comp_add_right (f := fun z ↦ w z (curlIndexPair m).1) a]

private lemma fderiv_second_symm_scalar {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x v w : Vec3) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hs := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) w v
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs

private lemma gradient_coord_eq_fderiv (φ : Vec3 → ℝ) (y : Vec3) (i : Fin 3) :
    ∇ φ y i = fderiv ℝ φ y (single i 1) := by
  have hi : ∇ φ y i = ⟪∇ φ y, single i 1⟫_ℝ := by rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

/-- For every $C^2$ scalar function $\varphi : \mathbb{R}^3 \to \mathbb{R}$,
$\mathrm{div}(\nabla \varphi)(x) = \Delta \varphi(x)$. -/
theorem spatialDiv_gradient_eq_laplacian {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Vec3) :
    spatialDiv (∇ φ) x = Δ φ x := by
  let b := basisFun (Fin 3) ℝ
  have hbi : ∀ i : Fin 3, single i (1 : ℝ) = b i := fun i ↦ by simp [b]
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [spatialDiv_apply, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd]
  exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [gradient_coord_eq_fderiv, hbi]

/-- For every $C^2$ vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$,
$\mathrm{div}(\mathrm{curl}\,F)(x) = 0$. -/
theorem spatialDiv_vecCurl_eq_zero {F : Vec3 → Vec3} (hF : ContDiff ℝ 2 F) (x : Vec3) :
    spatialDiv (vecCurl F) x = 0 := by
  have hFc : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hd : ∀ k j : Fin 3, DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (single j 1)) x :=
    fun k j ↦ (((hFc k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      |>.differentiable one_ne_zero x
  rw [spatialDiv_apply, Fin.sum_univ_three]
  simp_rw [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]
  rw [fderiv_fun_sub (hd 2 1) (hd 1 2), fderiv_fun_sub (hd 0 2) (hd 2 0),
    fderiv_fun_sub (hd 1 0) (hd 0 1)]
  simp only [sub_apply]
  linarith [fderiv_second_symm_scalar (hFc 0) x (single 2 1) (single 1 1),
    fderiv_second_symm_scalar (hFc 1) x (single 2 1) (single 0 1),
    fderiv_second_symm_scalar (hFc 2) x (single 1 1) (single 0 1)]

/-- For every $C^2$ scalar function $\varphi : \mathbb{R}^3 \to \mathbb{R}$,
$\mathrm{curl}(\nabla \varphi)(x) = 0$. -/
theorem vecCurl_gradient_eq_zero {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Vec3) :
    vecCurl (∇ φ) x = 0 := by
  ext m; rw [vecCurl_apply, PiLp.zero_apply]
  simp_rw [gradient_coord_eq_fderiv]
  rw [fderiv_second_symm_scalar hφ x (single (curlIndexPair m).2 1) (single (curlIndexPair m).1 1),
    sub_self]

/-- For a $C^2$ divergence-free vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$,
$\Delta F(x) = -\mathrm{curl}(\mathrm{curl}\,F)(x)$. -/
theorem laplacian_eq_neg_vecCurl_vecCurl {F : Vec3 → Vec3} (hF : ContDiff ℝ 2 F)
    (hdiv : ∀ y, spatialDiv F y = 0) (x : Vec3) :
    Δ F x = -vecCurl (vecCurl F) x := by
  rw [laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl hF x,
    show spatialDiv F = 0 from funext hdiv]
  simp

private lemma laplacian_fderiv_apply_scalar {g : Vec3 → ℝ} (hg : ContDiff ℝ 3 g) (x v : Vec3) :
    Δ (fun y ↦ fderiv ℝ g y v) x = fderiv ℝ (Δ g) x v := by
  let b := basisFun (Fin 3) ℝ
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hgv : ContDiff ℝ 2 (fun y ↦ fderiv ℝ g y v) :=
    (hg.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hbk : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ fderiv ℝ g y (b k)) := fun k ↦
    (hg.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hlap_eq : Δ g = fun y ↦ ∑ k : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ g z (b k)) y (b k) :=
    funext fun y ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hg2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
  have hd_term : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z (b k)) y (b k)) x := fun k ↦
    (((hbk k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hgv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x),
    hlap_eq, fderiv_fun_sum fun k _ ↦ hd_term k]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y v) z (b k)) =
      fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (b k)) z v from
      funext fun z ↦ fderiv_second_symm_scalar hg2 z v (b k)]
  exact fderiv_second_symm_scalar (hbk k) x v (b k)

/-- For every $C^3$ vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$,
$\Delta(\mathrm{curl}\,F)(x) = \mathrm{curl}(\Delta F)(x)$. -/
theorem laplacian_vecCurl {F : Vec3 → Vec3} (hF : ContDiff ℝ 3 F) (x : Vec3) :
    Δ (vecCurl F) x = vecCurl (Δ F) x := by
  have hFc : ∀ k : Fin 3, ContDiff ℝ 3 (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hcurl2 : ContDiff ℝ 2 (vecCurl F) := hF.vecCurl (by norm_num)
  ext m
  have hclm := (hcurl2.contDiffAt (x := x)).laplacian_CLM_comp_left
    (l := (proj m : Vec3 →L[ℝ] ℝ))
  have hcomp : (⇑(proj m : Vec3 →L[ℝ] ℝ) ∘ vecCurl F) = fun y ↦ vecCurl F y m := rfl
  change (⇑(proj m : Vec3 →L[ℝ] ℝ) ∘ Δ (vecCurl F)) x = vecCurl (Δ F) x m
  rw [← hclm, hcomp]
  have hsub : (fun y ↦ vecCurl F y m) =
      (fun y ↦ fderiv ℝ (fun z ↦ F z (curlIndexPair m).2) y (single (curlIndexPair m).1 1)) -
      (fun y ↦ fderiv ℝ (fun z ↦ F z (curlIndexPair m).1) y (single (curlIndexPair m).2 1)) :=
    funext fun y ↦ vecCurl_apply F y m
  have hd1 : ContDiff ℝ 2
      (fun y ↦ fderiv ℝ (fun z ↦ F z (curlIndexPair m).2) y (single (curlIndexPair m).1 1)) :=
    ((hFc _).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd2 : ContDiff ℝ 2
      (fun y ↦ fderiv ℝ (fun z ↦ F z (curlIndexPair m).1) y (single (curlIndexPair m).2 1)) :=
    ((hFc _).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  rw [hsub, hd1.contDiffAt.laplacian_sub hd2.contDiffAt,
    laplacian_fderiv_apply_scalar (hFc _) x _, laplacian_fderiv_apply_scalar (hFc _) x _,
    vecCurl_apply]
  have hproj_lap : ∀ k : Fin 3, (fun y ↦ Δ F y k) = Δ (fun y ↦ F y k) := fun k ↦ funext fun y ↦
    ((hF.of_le (by norm_num)).contDiffAt (x := y)).laplacian_CLM_comp_left
      (l := (proj k : Vec3 →L[ℝ] ℝ)) |>.symm
  rw [hproj_lap _, hproj_lap _]

private lemma integral_mul_fderiv_eq_neg_fderiv_mul {g φ : Vec3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (j : Fin 3) :
    ∫ x : Vec3, g x * fderiv ℝ φ x (single j 1) =
      -∫ x : Vec3, fderiv ℝ g x (single j 1) * φ x := by
  have hweak := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := (⊤ : Opens Vec3)) hg.contDiffOn).hasWeakLineDerivOn (single j 1)
  let φ_tf : 𝓓((⊤ : Opens Vec3), ℝ) := ⟨φ, hφ, hφ_cs, subset_univ _⟩
  have heq := hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ_tf
  have hcoe : (φ_tf : Vec3 → ℝ) = φ := rfl
  have hlhs : (fun x : Vec3 ↦ g x * fderiv ℝ φ x (single j 1)) =
      fun x ↦ lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single j 1) • g x := funext fun x ↦ by
    rw [((φ_tf.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, hcoe, smul_eq_mul,
      mul_comm]
  have hrhs : (fun x : Vec3 ↦ fderiv ℝ g x (single j 1) * φ x) =
      fun x ↦ (φ_tf : Vec3 → ℝ) x • innerSL ℝ (∇ g x) (single j 1) := funext fun x ↦ by
    rw [innerSL_apply_apply, inner_gradient_left, hcoe, smul_eq_mul, mul_comm]
  rw [hlhs, hrhs]; exact heq

private lemma integrable_mul_fderiv_cs {g φ : Vec3 → ℝ}
    (hg : Continuous g) (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (j : Fin 3) :
    Integrable (fun x : Vec3 ↦ g x * fderiv ℝ φ x (single j 1)) volume :=
  (hg.mul (((hφ.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous))
    |>.integrable_of_hasCompactSupport (hφ_cs.fderiv_apply ℝ (single j 1)).mul_left

private lemma integrable_fderiv_mul_cs {g φ : Vec3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hφ : Continuous φ) (hφ_cs : HasCompactSupport φ) (j : Fin 3) :
    Integrable (fun x : Vec3 ↦ fderiv ℝ g x (single j 1) * φ x) volume :=
  ((((hg.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous).mul hφ)
    |>.integrable_of_hasCompactSupport hφ_cs.mul_left

private lemma integral_sub_pair_three {a₁ a₂ b₁ b₂ c₁ c₂ : Vec3 → ℝ}
    (ha₁ : Integrable a₁ volume) (ha₂ : Integrable a₂ volume)
    (hb₁ : Integrable b₁ volume) (hb₂ : Integrable b₂ volume)
    (hc₁ : Integrable c₁ volume) (hc₂ : Integrable c₂ volume) :
    ∫ x, (((a₁ x - a₂ x) + (b₁ x - b₂ x)) + (c₁ x - c₂ x)) =
      (((∫ x, a₁ x) - ∫ x, a₂ x) + ((∫ x, b₁ x) - ∫ x, b₂ x)) + ((∫ x, c₁ x) - ∫ x, c₂ x) := by
  rw [integral_add (f := fun x ↦ (a₁ x - a₂ x) + (b₁ x - b₂ x)) (g := fun x ↦ c₁ x - c₂ x)
      ((ha₁.sub ha₂).add (hb₁.sub hb₂)) (hc₁.sub hc₂),
    integral_add (f := fun x ↦ a₁ x - a₂ x) (g := fun x ↦ b₁ x - b₂ x)
      (ha₁.sub ha₂) (hb₁.sub hb₂),
    integral_sub ha₁ ha₂, integral_sub hb₁ hb₂, integral_sub hc₁ hc₂]

/-- Formal self-adjointness of the 3D curl on $\mathbb{R}^3$: for every $h \in C^1(\mathbb{R}^3;
\mathbb{R}^3)$ and $\Phi \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$,
$\int_{\mathbb{R}^3} \langle h, \mathrm{curl}\,\Phi \rangle =
\int_{\mathbb{R}^3} \langle \mathrm{curl}\,h, \Phi \rangle$. -/
theorem integral_inner_vecCurl_eq {h Φ : Vec3 → Vec3}
    (hh : ContDiff ℝ 1 h) (hΦ : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ∫ x : Vec3, ⟪h x, vecCurl Φ x⟫_ℝ = ∫ x : Vec3, ⟪vecCurl h x, Φ x⟫_ℝ := by
  have hhc : ∀ k : Fin 3, ContDiff ℝ 1 (fun y ↦ h y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hh
  have hΦc : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y ↦ Φ y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hΦ
  have hΦcs : ∀ k : Fin 3, HasCompactSupport (fun y ↦ Φ y k) :=
    fun k ↦ hΦ_cs.comp_left (map_zero (proj k : Vec3 →L[ℝ] ℝ))
  let P : Fin 3 → Fin 3 → Fin 3 → Vec3 → ℝ :=
    fun a b c x ↦ h x a * fderiv ℝ (fun y ↦ Φ y c) x (single b 1)
  let Q : Fin 3 → Fin 3 → Fin 3 → Vec3 → ℝ :=
    fun a b c x ↦ fderiv ℝ (fun y ↦ h y a) x (single b 1) * Φ x c
  have hPi : ∀ a b c, Integrable (P a b c) volume := fun a b c ↦
    integrable_mul_fderiv_cs (hhc a).continuous (hΦc c) (hΦcs c) b
  have hQi : ∀ a b c, Integrable (Q a b c) volume := fun a b c ↦
    integrable_fderiv_mul_cs (hhc a) (hΦc c).continuous (hΦcs c) b
  have hibp : ∀ a b c, ∫ x, P a b c x = -∫ x, Q a b c x := fun a b c ↦
    integral_mul_fderiv_eq_neg_fderiv_mul (hhc a) (hΦc c) (hΦcs c) b
  have hL : (fun x : Vec3 ↦ ⟪h x, vecCurl Φ x⟫_ℝ) = fun x ↦
      ((P 0 1 2 x - P 0 2 1 x) + (P 1 2 0 x - P 1 0 2 x)) + (P 2 0 1 x - P 2 1 0 x) :=
    funext fun x ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
        RCLike.inner_apply, conj_trivial, P]; ring
  have hR : (fun x : Vec3 ↦ ⟪vecCurl h x, Φ x⟫_ℝ) = fun x ↦
      ((Q 2 1 0 x - Q 1 2 0 x) + (Q 0 2 1 x - Q 2 0 1 x)) + (Q 1 0 2 x - Q 0 1 2 x) :=
    funext fun x ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
        RCLike.inner_apply, conj_trivial, Q]; ring
  rw [hL, hR,
    integral_sub_pair_three (hPi 0 1 2) (hPi 0 2 1) (hPi 1 2 0) (hPi 1 0 2) (hPi 2 0 1) (hPi 2 1 0),
    integral_sub_pair_three (hQi 2 1 0) (hQi 1 2 0) (hQi 0 2 1) (hQi 2 0 1) (hQi 1 0 2) (hQi 0 1 2),
    hibp 0 1 2, hibp 0 2 1, hibp 1 2 0, hibp 1 0 2, hibp 2 0 1, hibp 2 1 0]
  ring

/-- Every $C^1$ vector field $h : \mathbb{R}^3 \to \mathbb{R}^3$ with vanishing classical
divergence is distributionally divergence-free on $\mathbb{R}^3$. -/
theorem isDistributionalDivFreeOn_univ_of_spatialDiv_eq_zero {h : Vec3 → Vec3}
    (hh : ContDiff ℝ 1 h) (hdiv : ∀ x, spatialDiv h x = 0) :
    IsDistributionalDivFreeOn Set.univ h := by
  rw [isDistributionalDivFreeOn_def]
  refine ⟨locallyIntegrableOn_univ.mpr hh.continuous.locallyIntegrable,
    fun φ hφ hφ_cs _ ↦ ?_⟩
  rw [Measure.restrict_univ]
  have hhc : ∀ k : Fin 3, ContDiff ℝ 1 (fun y ↦ h y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hh
  let A : Fin 3 → Vec3 → ℝ := fun i x ↦ h x i * fderiv ℝ φ x (single i 1)
  let B : Fin 3 → Vec3 → ℝ := fun i x ↦ fderiv ℝ (fun y ↦ h y i) x (single i 1) * φ x
  have hAi : ∀ i, Integrable (A i) volume := fun i ↦
    integrable_mul_fderiv_cs (hhc i).continuous hφ hφ_cs i
  have hBi : ∀ i, Integrable (B i) volume := fun i ↦
    integrable_fderiv_mul_cs (hhc i) hφ.continuous hφ_cs i
  have hpt : (fun x : Vec3 ↦ ⟪h x, ∇ φ x⟫_ℝ) = fun x ↦ A 0 x + A 1 x + A 2 x := funext fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, gradient_coord_eq_fderiv, A]; ring
  rw [hpt, integral_add (f := fun x ↦ A 0 x + A 1 x) (g := A 2) ((hAi 0).add (hAi 1)) (hAi 2),
    integral_add (hAi 0) (hAi 1)]
  have hibp : ∀ i, ∫ x, A i x = -∫ x, B i x := fun i ↦
    integral_mul_fderiv_eq_neg_fderiv_mul (hhc i) hφ hφ_cs i
  rw [hibp 0, hibp 1, hibp 2]
  have hsum : (∫ x, B 0 x) + (∫ x, B 1 x) + (∫ x, B 2 x) = 0 := by
    rw [← integral_add (hBi 0) (hBi 1),
      ← integral_add (f := fun x ↦ B 0 x + B 1 x) (g := B 2) ((hBi 0).add (hBi 1)) (hBi 2)]
    have hz : (fun x ↦ B 0 x + B 1 x + B 2 x) = fun _ ↦ 0 := funext fun x ↦ by
      have hd := hdiv x
      rw [spatialDiv_apply, Fin.sum_univ_three] at hd
      dsimp only [B]; linear_combination φ x * hd
    rw [hz, integral_zero]
  linarith

/-- Every $C^1$ vector field $h : \mathbb{R}^3 \to \mathbb{R}^3$ with vanishing classical curl is
distributionally curl-free on $\mathbb{R}^3$. -/
theorem isDistributionalCurlFreeOn_univ_of_vecCurl_eq_zero {h : Vec3 → Vec3}
    (hh : ContDiff ℝ 1 h) (hcurl : ∀ x, vecCurl h x = 0) :
    IsDistributionalCurlFreeOn Set.univ h := by
  rw [isDistributionalCurlFreeOn_def]
  refine ⟨locallyIntegrableOn_univ.mpr hh.continuous.locallyIntegrable,
    fun Φ hΦ hΦ_cs _ ↦ ?_⟩
  rw [Measure.restrict_univ, integral_inner_vecCurl_eq hh hΦ hΦ_cs]; simp [hcurl]

private lemma fderiv_fst_eq_comp_inl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E × ℝ → ℝ} {x : E} {s : ℝ} (hψ : DifferentiableAt ℝ ψ (x, s)) :
    fderiv ℝ (fun y ↦ ψ (y, s)) x = (fderiv ℝ ψ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hcomp : HasFDerivAt (fun y : E ↦ (y, s)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
  have hfun : (ψ ∘ fun y : E ↦ (y, s)) = fun y ↦ ψ (y, s) := rfl
  rw [← hfun]; exact (hψ.hasFDerivAt.comp x hcomp).fderiv

private lemma deriv_snd_eq_fderiv_inr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E × ℝ → ℝ} {x : E} {t : ℝ} (hψ : DifferentiableAt ℝ ψ (x, t)) :
    deriv (fun s ↦ ψ (x, s)) t = fderiv ℝ ψ (x, t) (0, 1) := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hfun : (ψ ∘ fun s : ℝ ↦ (x, s)) = fun s ↦ ψ (x, s) := rfl
  rw [← hfun]; exact (hψ.hasFDerivAt.comp_hasDerivAt t hcomp).deriv

private lemma deriv_fderiv_fst_eq_fderiv_deriv_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x v : E) (t : ℝ) :
    deriv (fun s ↦ fderiv ℝ (fun y ↦ ψ (y, s)) x v) t =
      fderiv ℝ (fun y ↦ deriv (fun s ↦ ψ (y, s)) t) x v := by
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hf_fst : ∀ s : ℝ, fderiv ℝ (fun y ↦ ψ (y, s)) x v = fderiv ℝ ψ (x, s) (v, 0) := fun s ↦ by
    rw [fderiv_fst_eq_comp_inl (hψ.differentiable (by norm_num) (x, s))]; rfl
  have hf_snd : ∀ y : E, deriv (fun s ↦ ψ (y, s)) t = fderiv ℝ ψ (y, t) (0, 1) := fun y ↦
    deriv_snd_eq_fderiv_inr (hψ.differentiable (by norm_num) (y, t))
  simp_rw [hf_fst, hf_snd]
  have hclm_v : DifferentiableAt ℝ (fun z : E × ℝ ↦ fderiv ℝ ψ z (v, 0)) (x, t) :=
    (hψ1.clm_apply contDiff_const).differentiable one_ne_zero (x, t)
  have hclm_t : DifferentiableAt ℝ (fun z : E × ℝ ↦ fderiv ℝ ψ z (0, 1)) (x, t) :=
    (hψ1.clm_apply contDiff_const).differentiable one_ne_zero (x, t)
  rw [deriv_snd_eq_fderiv_inr hclm_v,
    congr_arg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fst_eq_comp_inl hclm_t)]
  change fderiv ℝ (fun z ↦ fderiv ℝ ψ z (v, 0)) (x, t) (0, 1) =
    fderiv ℝ (fun z ↦ fderiv ℝ ψ z (0, 1)) (x, t) (v, 0)
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) (x, t) := hψ1.differentiable one_ne_zero (x, t)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hψ.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp) (0, 1) (v, 0)

private lemma deriv_snd_coord {u : Vec3 × ℝ → Vec3} (hu : ContDiff ℝ 1 u) (y : Vec3) (t : ℝ)
    (i : Fin 3) :
    deriv (fun s ↦ u (y, s)) t i = deriv (fun s ↦ u (y, s) i) t := by
  have hd : DifferentiableAt ℝ (fun s ↦ u (y, s)) t :=
    (hu.differentiable one_ne_zero (y, t)).comp t
      ((differentiableAt_const y).prodMk differentiableAt_id)
  have hfun : (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ fun s ↦ u (y, s)) = fun s ↦ u (y, s) i := rfl
  rw [← hfun]
  exact ((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm

private lemma differentiableAt_snd_fderiv_coord {u : Vec3 × ℝ → Vec3} (hu : ContDiff ℝ 2 u)
    (k j : Fin 3) (x : Vec3) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fun y ↦ u (y, s) k) x (single j 1)) t := by
  have huk : ContDiff ℝ 2 (fun z : Vec3 × ℝ ↦ u z k) := (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have heq : (fun s ↦ fderiv ℝ (fun y ↦ u (y, s) k) x (single j 1)) =
      fun s ↦ fderiv ℝ (fun z : Vec3 × ℝ ↦ u z k) (x, s) (single j 1, 0) := funext fun s ↦ by
    rw [fderiv_fst_eq_comp_inl (huk.differentiable (by norm_num) (x, s))]; rfl
  rw [heq]
  exact (((huk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
    one_ne_zero (x, t)).comp t ((differentiableAt_const x).prodMk differentiableAt_id)

/-- Temporal differentiation commutes with spatial divergence for every $C^2$ space-time vector
field $u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$. -/
theorem deriv_spatialDiv_eq_spatialDiv_deriv {u : Vec3 × ℝ → Vec3} (hu : ContDiff ℝ 2 u)
    (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ spatialDiv (fun y ↦ u (y, s)) x) t =
      spatialDiv (fun y ↦ deriv (fun s ↦ u (y, s)) t) x := by
  have huc : ∀ i : Fin 3, ContDiff ℝ 2 (fun z : Vec3 × ℝ ↦ u z i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  rw [show (fun s ↦ spatialDiv (fun y ↦ u (y, s)) x) =
      fun s ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ u (y, s) i) x (single i 1) from
      funext fun s ↦ spatialDiv_apply _ x,
    deriv_fun_sum fun i _ ↦ differentiableAt_snd_fderiv_coord hu i i x t, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ deriv (fun s ↦ u (y, s)) t i) = fun y ↦ deriv (fun s ↦ u (y, s) i) t from
    funext fun y ↦ deriv_snd_coord (hu.of_le (by norm_num)) y t i]
  exact deriv_fderiv_fst_eq_fderiv_deriv_snd (huc i) x (single i 1) t

/-- Temporal differentiation commutes with spatial curl for every $C^2$ space-time vector field
$u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$. -/
theorem deriv_vecCurl_eq_vecCurl_deriv {u : Vec3 × ℝ → Vec3} (hu : ContDiff ℝ 2 u)
    (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ vecCurl (fun y ↦ u (y, s)) x) t =
      vecCurl (fun y ↦ deriv (fun s ↦ u (y, s)) t) x := by
  have huc : ∀ i : Fin 3, ContDiff ℝ 2 (fun z : Vec3 × ℝ ↦ u z i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hd_curl : DifferentiableAt ℝ (fun s ↦ vecCurl (fun y ↦ u (y, s)) x) t :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.differentiableAt).comp t <|
      differentiableAt_pi.mpr fun m ↦
        (differentiableAt_snd_fderiv_coord hu _ _ x t).sub
          (differentiableAt_snd_fderiv_coord hu _ _ x t)
  ext m
  have hfun : (⇑(proj m : Vec3 →L[ℝ] ℝ) ∘ fun s ↦ vecCurl (fun y ↦ u (y, s)) x) =
      fun s ↦ vecCurl (fun y ↦ u (y, s)) x m := rfl
  have hproj := ((proj m : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd_curl.hasDerivAt).deriv
  rw [hfun] at hproj
  rw [show deriv (fun s ↦ vecCurl (fun y ↦ u (y, s)) x) t m =
      deriv (fun s ↦ vecCurl (fun y ↦ u (y, s)) x m) t from hproj.symm]
  simp_rw [vecCurl_apply]
  rw [deriv_fun_sub (differentiableAt_snd_fderiv_coord hu _ _ x t)
      (differentiableAt_snd_fderiv_coord hu _ _ x t),
    show (fun y ↦ deriv (fun s ↦ u (y, s)) t (curlIndexPair m).2) =
      fun y ↦ deriv (fun s ↦ u (y, s) (curlIndexPair m).2) t from
      funext fun y ↦ deriv_snd_coord (hu.of_le (by norm_num)) y t _,
    show (fun y ↦ deriv (fun s ↦ u (y, s)) t (curlIndexPair m).1) =
      fun y ↦ deriv (fun s ↦ u (y, s) (curlIndexPair m).1) t from
      funext fun y ↦ deriv_snd_coord (hu.of_le (by norm_num)) y t _,
    deriv_fderiv_fst_eq_fderiv_deriv_snd (huc _) x _ t,
    deriv_fderiv_fst_eq_fderiv_deriv_snd (huc _) x _ t]

/-- Temporal differentiation commutes with spatial gradient for every $C^2$ space-time scalar
function $\varphi : E \times \mathbb{R} \to \mathbb{R}$ on a real Hilbert space $E$. -/
theorem deriv_gradient_eq_gradient_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : E) (t : ℝ) :
    deriv (fun s ↦ ∇ (fun y ↦ φ (y, s)) x) t = ∇ (fun y ↦ deriv (fun s ↦ φ (y, s)) t) x := by
  have hd_fderiv : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fun y ↦ φ (y, s)) x) t := by
    rw [show (fun s ↦ fderiv ℝ (fun y ↦ φ (y, s)) x) =
        fun s ↦ (fderiv ℝ φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) from
        funext fun s ↦ fderiv_fst_eq_comp_inl (hφ.differentiable (by norm_num) (x, s))]
    let compInl : (E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)
    exact compInl.differentiableAt.comp t
      (((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, t)).comp t
        ((differentiableAt_const x).prodMk differentiableAt_id))
  have hd_grad : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ φ (y, s)) x) t :=
    ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
      ).comp t hd_fderiv
  refine ext_inner_right ℝ fun v ↦ ?_
  have hL := ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hd_grad.hasDerivAt).deriv
  have hfun : (⇑(innerSL ℝ v) ∘ fun s ↦ ∇ (fun y ↦ φ (y, s)) x) =
      fun s ↦ ⟪∇ (fun y ↦ φ (y, s)) x, v⟫_ℝ :=
    funext fun s ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [hfun, innerSL_apply_apply, real_inner_comm] at hL
  rw [← hL, inner_gradient_left]
  simp_rw [inner_gradient_left]
  exact deriv_fderiv_fst_eq_fderiv_deriv_snd hφ x v t

end VectorCalculus

/-! ### Canonical 3D Coulomb potential -/

section CoulombPotential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical three-dimensional Coulomb (Newtonian) potential
$(G_3 \star f)(x) = \int_{\mathbb{R}^3} \frac{1}{4\pi\|x - y\|} f(y)\,dy$. -/
def coulombPotential3D (f : Vec3 → F) : Vec3 → F :=
  TauCeti.newtonianKernel 3 ⋆ f

/-- Definitional unfolding of `coulombPotential3D` as convolution with
`TauCeti.newtonianKernel 3`. -/
lemma coulombPotential3D_def (f : Vec3 → F) :
    coulombPotential3D f = TauCeti.newtonianKernel 3 ⋆ f := by rfl

/-- Pointwise integral formula for `coulombPotential3D f` via the three-dimensional Newtonian kernel
$(4\pi \|x - y\|)^{-1}$. -/
@[grind =]
theorem coulombPotential3D_apply (f : Vec3 → F) (x : Vec3) :
    coulombPotential3D f x = ∫ y : Vec3, (4 * Real.pi * ‖x - y‖)⁻¹ • f y := by
  rw [coulombPotential3D_def, convolution_lsmul_swap]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [TauCeti.newtonianKernel_three])

/-- Factored integral formula `(4 * Real.pi)⁻¹ • ∫ y, ‖x - y‖⁻¹ • f y` for `coulombPotential3D`. -/
theorem coulombPotential3D_eq_inv_four_pi_smul (f : Vec3 → F) (x : Vec3) :
    coulombPotential3D f x = (4 * Real.pi)⁻¹ • ∫ y : Vec3, ‖x - y‖⁻¹ • f y := by
  rw [coulombPotential3D_apply, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_smul, ← mul_inv, mul_comm (4 * Real.pi) ‖x - y‖]

/-- The 3D Coulomb potential of the zero function vanishes identically. -/
@[simp]
theorem coulombPotential3D_zero : coulombPotential3D (0 : Vec3 → F) = 0 := by
  rw [coulombPotential3D_def]; exact convolution_zero

/-- The 3D Coulomb potential commutes with negation. -/
@[simp]
theorem coulombPotential3D_neg (f : Vec3 → F) :
    coulombPotential3D (-f) = -coulombPotential3D f := by
  ext x
  rw [coulombPotential3D_apply, Pi.neg_apply, coulombPotential3D_apply, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)

/-- The 3D Coulomb potential commutes with scalar multiplication. -/
@[simp]
theorem coulombPotential3D_smul (c : ℝ) (f : Vec3 → F) :
    coulombPotential3D (c • f) = c • coulombPotential3D f := by
  rw [coulombPotential3D_def, coulombPotential3D_def]; exact convolution_smul

private lemma convolutionExists_newtonian3 {f : Vec3 → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ConvolutionExists (TauCeti.newtonianKernel 3) f (lsmul ℝ ℝ) volume :=
  hc.convolutionExists_right (lsmul ℝ ℝ) (TauCeti.locallyIntegrable_newtonianKernel 3) hf

/-- Additivity of `coulombPotential3D` for continuous compactly supported fields. -/
theorem coulombPotential3D_add {f g : Vec3 → F}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    coulombPotential3D (f + g) = coulombPotential3D f + coulombPotential3D g := by
  rw [coulombPotential3D_def, coulombPotential3D_def, coulombPotential3D_def]
  exact (convolutionExists_newtonian3 hf hfc).distrib_add (convolutionExists_newtonian3 hg hgc)

/-- Subtractivity of `coulombPotential3D` for continuous compactly supported fields. -/
theorem coulombPotential3D_sub {f g : Vec3 → F}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    coulombPotential3D (f - g) = coulombPotential3D f - coulombPotential3D g := by
  rw [sub_eq_add_neg, coulombPotential3D_add hf hfc hg.neg hgc.neg, coulombPotential3D_neg,
    ← sub_eq_add_neg]

/-- Continuous linear maps between Banach spaces commute with `coulombPotential3D` on continuous
compactly supported functions. -/
theorem coulombPotential3D_comp_clm [CompleteSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G) {f : Vec3 → F} (hf : Continuous f)
    (hc : HasCompactSupport f) (x : Vec3) :
    L (coulombPotential3D f x) = coulombPotential3D (fun y ↦ L (f y)) x := by
  rw [coulombPotential3D_def, coulombPotential3D_def, convolution_lsmul, convolution_lsmul]
  have hint : Integrable (fun t : Vec3 ↦ TauCeti.newtonianKernel 3 t • f (x - t)) volume :=
    convolutionExists_newtonian3 hf hc x
  exact (L.integral_comp_comm hint).symm.trans
    (integral_congr_ae (Eventually.of_forall fun t ↦ by simp))

/-- Smoothness preservation for `coulombPotential3D`: if `f` is $C^k$ with compact support, then
`coulombPotential3D f` is $C^k$. -/
theorem contDiff_coulombPotential3D {k : ℕ∞} {f : Vec3 → F}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ContDiff ℝ k (coulombPotential3D f) :=
  TauCeti.contDiff_newtonianKernel_convolution hf hc

/-- Poisson's equation for the 3D Coulomb potential: $\Delta(G_3 \star f) = -f$ for every $C^2$
compactly supported function $f : \mathbb{R}^3 \to F$ with values in a Banach space $F$. -/
theorem laplacian_coulombPotential3D [CompleteSpace F] {f : Vec3 → F}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Δ (coulombPotential3D f) = -f :=
  TauCeti.laplacian_newtonianKernel_convolution (by norm_num) (by norm_num) hf hc

/-- Uniqueness for Poisson's equation with decay at infinity: every $C^2$ function
$v : \mathbb{R}^3 \to F$ valued in a Banach space $F$ satisfying $\Delta v = -f$ for
$f \in C^2_c(\mathbb{R}^3; F)$ and $v(x) \to 0$ as $\|x\| \to \infty$ equals
`coulombPotential3D f`. -/
theorem eq_coulombPotential3D_of_laplacian_eq_neg [CompleteSpace F] {f : Vec3 → F}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {v : Vec3 → F} (hv : ContDiff ℝ 2 v)
    (hΔ : Δ v = -f) (ht : Tendsto v (cocompact Vec3) (𝓝 0)) :
    v = coulombPotential3D f := by
  rw [coulombPotential3D_def]
  exact TauCeti.eq_newtonianKernel_convolution_of_laplacian_eq_neg (by decide) hf hc hv hΔ ht

/-- Translation invariance of the 3D Coulomb potential. -/
theorem coulombPotential3D_translate (f : Vec3 → F) (a x : Vec3) :
    coulombPotential3D (fun y ↦ f (y + a)) x = coulombPotential3D f (x + a) := by
  rw [coulombPotential3D_apply, coulombPotential3D_apply]
  have hchg := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun z : Vec3 ↦ (4 * Real.pi * ‖x + a - z‖)⁻¹ • f z) a
  refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans hchg
  rw [show x + a - (y + a) = x - y by abel]

/-- Decay at infinity of `coulombPotential3D f` for continuous compactly supported `f`. -/
theorem tendsto_coulombPotential3D_cocompact {f : Vec3 → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (coulombPotential3D f) (cocompact Vec3) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hint : Integrable f volume := hf.integrable_of_hasCompactSupport hc
  have hlim : Tendsto (fun x : Vec3 ↦ (4 * Real.pi * (‖x‖ - R))⁻¹ * ∫ t, ‖f t‖)
      (cocompact Vec3) (𝓝 0) := by
    have hinv : Tendsto (fun x : Vec3 ↦ (4 * Real.pi * (‖x‖ - R))⁻¹) (cocompact Vec3) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <| (tendsto_atTop_add_const_right _ (-R)
        (tendsto_norm_cocompact_atTop (E := Vec3))).const_mul_atTop
        (by positivity : (0 : ℝ) < 4 * Real.pi)
    simpa [sub_eq_add_neg] using hinv.mul_const (∫ t, ‖f t‖)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  have hsub : 0 < ‖x‖ - R := sub_pos.mpr hx
  have hintx : Integrable (fun t : Vec3 ↦ (4 * Real.pi * ‖x - t‖)⁻¹ • f t) volume := by
    refine ((convolutionExists_newtonian3 hf hc x).comp_sub_left x).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [lsmul_apply]; rw [sub_sub_cancel, TauCeti.newtonianKernel_three]
  have hbd : ∀ t : Vec3, ‖(4 * Real.pi * ‖x - t‖)⁻¹ • f t‖ ≤
      (4 * Real.pi * (‖x‖ - R))⁻¹ * ‖f t‖ := fun t ↦ by
    by_cases ht : f t = 0
    · simp [ht]
    · have htR : ‖t‖ ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using hR (subset_tsupport f ht)
      have hxt_pos : 0 < ‖x - t‖ := lt_of_lt_of_le hsub (by linarith [norm_sub_norm_le x t])
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (mul_pos (by positivity) hxt_pos)
        (by positivity)).mpr (by nlinarith [Real.pi_pos, norm_sub_norm_le x t])) (norm_nonneg _)
  rw [coulombPotential3D_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [integral_const_mul] using
    integral_mono hintx.norm (hint.norm.const_mul (4 * Real.pi * (‖x‖ - R))⁻¹) hbd

/-- Quantitative $O(\|x\|^{-2})$ decay bound on the Fréchet derivative of `coulombPotential3D f`
outside a closed ball containing the support of `f`. -/
theorem norm_fderiv_coulombPotential3D_le {f : Vec3 → F} (_hf : Integrable f) {R : ℝ}
    (hR : Function.support f ⊆ closedBall 0 R) {x : Vec3} (hx : R < ‖x‖) :
    ‖fderiv ℝ (coulombPotential3D f) x‖ ≤
      ((3 : ℝ) * volume.real (ball (0 : Vec3) 1))⁻¹ * (‖x‖ - R) ^ (-(2 : ℝ)) * ∫ t, ‖f t‖ := by
  have h := TauCeti.norm_fderiv_newtonianKernel_convolution_le (n := 3) (f := f) hR hx
  rw [show (1 - ((3 : ℕ) : ℝ)) = -(2 : ℝ) by norm_num] at h
  simpa [coulombPotential3D_def] using h

/-- Decay at infinity of the Fréchet derivative of `coulombPotential3D f` for continuous compactly
supported `f`. -/
theorem tendsto_fderiv_coulombPotential3D_cocompact {f : Vec3 → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fderiv ℝ (coulombPotential3D f)) (cocompact Vec3) (𝓝 0) := by
  set C : ℝ := ((3 : ℝ) * volume.real (ball (0 : Vec3) 1))⁻¹
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hlim : Tendsto (fun x : Vec3 ↦ C * (‖x‖ - R) ^ (-(2 : ℝ)) * ∫ t, ‖f t‖)
      (cocompact Vec3) (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := (2 : ℝ)) (by norm_num)).comp
      (tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cocompact_atTop (E := Vec3)))
    simpa [Function.comp_def, sub_eq_add_neg] using (h.const_mul C).mul_const (∫ t, ‖f t‖)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  exact norm_fderiv_coulombPotential3D_le (hf.integrable_of_hasCompactSupport hc)
    ((subset_tsupport f).trans hR) hx

/-- Directional derivative commutation for `coulombPotential3D` on $C^1$ compactly supported
functions. -/
theorem fderiv_coulombPotential3D_apply {f : Vec3 → F}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x v : Vec3) :
    fderiv ℝ (coulombPotential3D f) x v = coulombPotential3D (fun y ↦ fderiv ℝ f y v) x :=
  hc.fderiv_convolution_right_apply (lsmul ℝ ℝ) (TauCeti.locallyIntegrable_newtonianKernel 3)
    hf x v

/-- Gradient commutes with `coulombPotential3D` on $C^1$ compactly supported scalar functions. -/
theorem gradient_coulombPotential3D {φ : Vec3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : Vec3) :
    ∇ (coulombPotential3D φ) x = coulombPotential3D (∇ φ) x := by
  ext i
  rw [gradient_coord_eq_fderiv, fderiv_coulombPotential3D_apply hφ hc x (single i 1)]
  have hproj := coulombPotential3D_comp_clm (proj i : Vec3 →L[ℝ] ℝ)
    (hφ.continuous_gradient one_ne_zero) hc.gradient x
  exact (congr_arg (fun g ↦ coulombPotential3D g x)
    (funext fun y ↦ (gradient_coord_eq_fderiv φ y i).symm)).trans hproj.symm

/-- Spatial divergence commutes with `coulombPotential3D` on $C^1$ compactly supported vector
fields. -/
theorem spatialDiv_coulombPotential3D {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (x : Vec3) :
    spatialDiv (coulombPotential3D F) x = coulombPotential3D (spatialDiv F) x := by
  have hFc : ∀ i : Fin 3, ContDiff ℝ 1 (fun y ↦ F y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hFcs : ∀ i : Fin 3, HasCompactSupport (fun y ↦ F y i) :=
    fun i ↦ hc.comp_left (map_zero (proj i : Vec3 →L[ℝ] ℝ))
  have hcoord : ∀ i : Fin 3,
      (fun y ↦ coulombPotential3D F y i) = coulombPotential3D (fun y ↦ F y i) := fun i ↦
    funext fun y ↦ coulombPotential3D_comp_clm (proj i : Vec3 →L[ℝ] ℝ) hF.continuous hc y
  have hcd : ∀ i : Fin 3, Continuous (fun y ↦ fderiv ℝ (fun z ↦ F z i) y (single i 1)) :=
    fun i ↦ ((hFc i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ i : Fin 3, HasCompactSupport (fun y ↦ fderiv ℝ (fun z ↦ F z i) y (single i 1)) :=
    fun i ↦ (hFcs i).fderiv_apply ℝ (single i 1)
  have hterm : ∀ i : Fin 3, fderiv ℝ (fun y ↦ coulombPotential3D F y i) x (single i 1) =
      coulombPotential3D (fun y ↦ fderiv ℝ (fun z ↦ F z i) y (single i 1)) x := fun i ↦ by
    rw [hcoord i, fderiv_coulombPotential3D_apply (hFc i) (hFcs i) x (single i 1)]
  rw [spatialDiv_apply]; simp_rw [hterm]
  rw [Fin.sum_univ_three, ← Pi.add_apply,
    ← coulombPotential3D_add (hcd 0) (hcs 0) (hcd 1) (hcs 1), ← Pi.add_apply,
    ← coulombPotential3D_add ((hcd 0).add (hcd 1)) ((hcs 0).add (hcs 1)) (hcd 2) (hcs 2)]
  exact congr_arg (fun g ↦ coulombPotential3D g x) (funext fun y ↦ by
    rw [spatialDiv_apply, Fin.sum_univ_three]; rfl)

/-- Spatial curl commutes with `coulombPotential3D` on $C^1$ compactly supported vector fields. -/
theorem vecCurl_coulombPotential3D {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (x : Vec3) :
    vecCurl (coulombPotential3D F) x = coulombPotential3D (vecCurl F) x := by
  have hFc : ∀ i : Fin 3, ContDiff ℝ 1 (fun y ↦ F y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hFcs : ∀ i : Fin 3, HasCompactSupport (fun y ↦ F y i) :=
    fun i ↦ hc.comp_left (map_zero (proj i : Vec3 →L[ℝ] ℝ))
  have hcoord : ∀ i : Fin 3,
      (fun y ↦ coulombPotential3D F y i) = coulombPotential3D (fun y ↦ F y i) := fun i ↦
    funext fun y ↦ coulombPotential3D_comp_clm (proj i : Vec3 →L[ℝ] ℝ) hF.continuous hc y
  ext m
  rw [vecCurl_apply, hcoord _, hcoord _, fderiv_coulombPotential3D_apply (hFc _) (hFcs _) x _,
    fderiv_coulombPotential3D_apply (hFc _) (hFcs _) x _, ← Pi.sub_apply, ← coulombPotential3D_sub
      (((hFc _).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hFcs _).fderiv_apply ℝ _)
      (((hFc _).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hFcs _).fderiv_apply ℝ _)]
  have hproj := coulombPotential3D_comp_clm (proj m : Vec3 →L[ℝ] ℝ)
    (hF.vecCurl (m := 0) (by norm_num)).continuous hc.vecCurl x
  exact (congr_arg (fun g ↦ coulombPotential3D g x)
    (funext fun y ↦ (vecCurl_apply F y m).symm)).trans hproj.symm

end CoulombPotential

/-! ### Harmonic $L^q$ Liouville vanishing -/

section HarmonicLiouville

/-- Scalar harmonic $L^q$ Liouville theorem: on a nontrivial finite-dimensional real inner product
space $E$ with additive Haar measure $\mu$, any $C^2$ harmonic function $f \in L^q(\mu)$ with
$1 \le q < \infty$ vanishes identically. -/
theorem eq_zero_of_laplacian_eq_zero_of_memLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {q : ENNReal} (hf : ContDiff ℝ 2 f) (hfq : MemLp f q μ)
    (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤) (hΔ : ∀ x, Δ f x = 0) :
    ∀ x, f x = 0 := by
  have htend : Tendsto f (cocompact E) (𝓝 0) :=
    TauCeti.tendsto_cocompact_of_memLp_of_abs_laplacian_le (K := 0)
      (Eventually.of_forall fun _ ↦ hf.contDiffAt) hfq hq1 hqtop
      (Eventually.of_forall fun x ↦ by simp [hΔ x])
  have hharm : HarmonicOnNhd f univ := fun _ _ ↦ ⟨hf.contDiffAt, Eventually.of_forall hΔ⟩
  exact congr_fun (hharm.eq_zero_of_tendsto_cocompact htend)

/-- Vector-valued harmonic Liouville vanishing on $\mathbb{R}^3$ under decay at infinity: every
$C^2$ vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$ with $\Delta F = 0$ and
$F(x) \to 0$ as $\|x\| \to \infty$ vanishes identically. -/
theorem vec_eq_zero_of_laplacian_eq_zero_of_tendsto_cocompact {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (hΔ : ∀ x, Δ F x = 0)
    (ht : Tendsto F (cocompact Vec3) (𝓝 0)) :
    ∀ x, F x = 0 := by
  have hharm : HarmonicOnNhd F univ := fun _ _ ↦ ⟨hF.contDiffAt, Eventually.of_forall hΔ⟩
  exact congr_fun (hharm.eq_zero_of_tendsto_cocompact ht)

/-- Vector-valued harmonic $L^q$ Liouville theorem on $\mathbb{R}^3$: every $C^2$ vector field
$F \in L^q(\mathbb{R}^3; \mathbb{R}^3)$ ($1 \le q < \infty$) with $\Delta F = 0$ vanishes
identically. -/
theorem vec_eq_zero_of_laplacian_eq_zero_of_memLp {F : Vec3 → Vec3} {q : ENNReal}
    (hF : ContDiff ℝ 2 F) (hFq : MemLp F q volume) (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤)
    (hΔ : ∀ x, Δ F x = 0) :
    ∀ x, F x = 0 := fun x ↦ by
  ext i; rw [PiLp.zero_apply]
  have hFi : ContDiff ℝ 2 (fun y ↦ F y i) := (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hFiq : MemLp (fun y ↦ F y i) q volume := (proj i : Vec3 →L[ℝ] ℝ).comp_memLp' hFq
  have hΔi : ∀ y, Δ (fun z ↦ F z i) y = 0 := fun y ↦ by
    have hclm := (hF.contDiffAt (x := y)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))
    have hcomp : (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ F) = fun z ↦ F z i := rfl
    rw [← hcomp, hclm, Function.comp_apply, hΔ y, map_zero]
  exact eq_zero_of_laplacian_eq_zero_of_memLp hFi hFiq hq1 hqtop hΔi x

end HarmonicLiouville

/-! ### Helmholtz–Hodge decomposition and Biot–Savart operators -/

section HelmholtzBiotSavart

private lemma tendsto_vec3_zero {g : Vec3 → Vec3}
    (h : ∀ i : Fin 3, Tendsto (fun x ↦ g x i) (cocompact Vec3) (𝓝 0)) :
    Tendsto g (cocompact Vec3) (𝓝 0) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm
  have hpi : Tendsto (fun x i ↦ g x i) (cocompact Vec3) (𝓝 0) := tendsto_pi_nhds.mpr h
  have hcomp : (e ∘ fun x i ↦ g x i) = g := funext fun x ↦ by ext i; rfl
  simpa [hcomp, e] using (e.continuous.tendsto 0).comp hpi

/-- Scalar potential $\Phi = G_3 \star (\mathrm{div}\,F)$ in the 3D Helmholtz–Hodge
decomposition of $F : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def helmholtzScalarPotential (F : Vec3 → Vec3) : Vec3 → ℝ :=
  coulombPotential3D (spatialDiv F)

lemma helmholtzScalarPotential_def (F : Vec3 → Vec3) :
    helmholtzScalarPotential F = coulombPotential3D (spatialDiv F) := by rfl

@[simp, grind =]
lemma helmholtzScalarPotential_apply (F : Vec3 → Vec3) (x : Vec3) :
    helmholtzScalarPotential F x = coulombPotential3D (spatialDiv F) x := by rfl

/-- Vector potential $A = G_3 \star (\mathrm{curl}\,F)$ in the 3D Helmholtz–Hodge decomposition
of $F : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def helmholtzVectorPotential (F : Vec3 → Vec3) : Vec3 → Vec3 :=
  coulombPotential3D (vecCurl F)

lemma helmholtzVectorPotential_def (F : Vec3 → Vec3) :
    helmholtzVectorPotential F = coulombPotential3D (vecCurl F) := by rfl

@[simp, grind =]
lemma helmholtzVectorPotential_apply (F : Vec3 → Vec3) (x : Vec3) :
    helmholtzVectorPotential F x = coulombPotential3D (vecCurl F) x := by rfl

/-- Three-dimensional Biot–Savart operator $\mathcal{B}(F) = \mathrm{curl}(G_3 \star F)$. -/
def biotSavartOp (F : Vec3 → Vec3) : Vec3 → Vec3 :=
  vecCurl (coulombPotential3D F)

lemma biotSavartOp_def (F : Vec3 → Vec3) :
    biotSavartOp F = vecCurl (coulombPotential3D F) := by rfl

@[simp, grind =]
lemma biotSavartOp_apply (F : Vec3 → Vec3) (x : Vec3) :
    biotSavartOp F x = vecCurl (coulombPotential3D F) x := by rfl

/-- The Biot–Savart operator vanishes on the zero field. -/
@[simp]
theorem biotSavartOp_zero : biotSavartOp (0 : Vec3 → Vec3) = 0 := by
  funext x; rw [biotSavartOp_apply, coulombPotential3D_zero, vecCurl_zero]; rfl

/-- The Biot–Savart operator commutes with negation. -/
theorem biotSavartOp_neg (F : Vec3 → Vec3) : biotSavartOp (-F) = -biotSavartOp F := by
  funext x; rw [biotSavartOp_apply, coulombPotential3D_neg, vecCurl_neg]; rfl

/-- The Biot–Savart operator commutes with scalar multiplication. -/
theorem biotSavartOp_smul (c : ℝ) (F : Vec3 → Vec3) :
    biotSavartOp (c • F) = c • biotSavartOp F := by
  funext x; rw [biotSavartOp_apply, coulombPotential3D_smul, vecCurl_smul]; rfl

/-- The $k$-fold iterated 3D curl $\mathrm{curl}^k F$. -/
def iteratedVecCurl (k : ℕ) (F : Vec3 → Vec3) : Vec3 → Vec3 :=
  vecCurl^[k] F

lemma iteratedVecCurl_def (k : ℕ) (F : Vec3 → Vec3) :
    iteratedVecCurl k F = vecCurl^[k] F := by rfl

@[simp, grind =]
lemma iteratedVecCurl_zero (F : Vec3 → Vec3) : iteratedVecCurl 0 F = F := by rfl

@[simp, grind =]
lemma iteratedVecCurl_succ (k : ℕ) (F : Vec3 → Vec3) :
    iteratedVecCurl (k + 1) F = vecCurl (iteratedVecCurl k F) :=
  Function.iterate_succ_apply' vecCurl k F

lemma iteratedVecCurl_succ_right (k : ℕ) (F : Vec3 → Vec3) :
    iteratedVecCurl (k + 1) F = iteratedVecCurl k (vecCurl F) :=
  Function.iterate_succ_apply vecCurl k F

lemma iteratedVecCurl_one (F : Vec3 → Vec3) : iteratedVecCurl 1 F = vecCurl F := by rfl

/-- Smoothness of the $k$-fold iterated curl: if $F$ is $C^n$ and $m + k \le n$, then
$\mathrm{curl}^k F$ is $C^m$. -/
theorem contDiff_iteratedVecCurl {k : ℕ} {m n : WithTop ℕ∞} {F : Vec3 → Vec3}
    (hF : ContDiff ℝ n F) (hmn : m + (k : WithTop ℕ∞) ≤ n) :
    ContDiff ℝ m (iteratedVecCurl k F) := by
  induction k generalizing m with
  | zero => simpa using hF.of_le hmn
  | succ k ih =>
    rw [iteratedVecCurl_succ]
    refine (ih (m := m + 1) ?_).vecCurl le_rfl
    have hcast : (m + 1) + (k : WithTop ℕ∞) = m + ((k + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast; ac_rfl
    exact hcast.trans_le hmn

/-- Compact support is preserved by `iteratedVecCurl`. -/
theorem hasCompactSupport_iteratedVecCurl {k : ℕ} {F : Vec3 → Vec3}
    (hF : HasCompactSupport F) : HasCompactSupport (iteratedVecCurl k F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih => rw [iteratedVecCurl_succ]; exact ih.vecCurl

/-- The $k$-fold iterated 3D Biot–Savart operator $\mathcal{B}^k F$. -/
def iteratedBiotSavartOp (k : ℕ) (F : Vec3 → Vec3) : Vec3 → Vec3 :=
  biotSavartOp^[k] F

lemma iteratedBiotSavartOp_def (k : ℕ) (F : Vec3 → Vec3) :
    iteratedBiotSavartOp k F = biotSavartOp^[k] F := by rfl

@[simp, grind =]
lemma iteratedBiotSavartOp_zero (F : Vec3 → Vec3) : iteratedBiotSavartOp 0 F = F := by rfl

@[simp, grind =]
lemma iteratedBiotSavartOp_succ (k : ℕ) (F : Vec3 → Vec3) :
    iteratedBiotSavartOp (k + 1) F = biotSavartOp (iteratedBiotSavartOp k F) :=
  Function.iterate_succ_apply' biotSavartOp k F

lemma iteratedBiotSavartOp_succ_right (k : ℕ) (F : Vec3 → Vec3) :
    iteratedBiotSavartOp (k + 1) F = iteratedBiotSavartOp k (biotSavartOp F) :=
  Function.iterate_succ_apply biotSavartOp k F

lemma iteratedBiotSavartOp_one (F : Vec3 → Vec3) :
    iteratedBiotSavartOp 1 F = biotSavartOp F := by rfl

/-- Regularity of the Biot–Savart operator: if $F$ is $C^n$ with compact support and
$m + 1 \le n$, then `biotSavartOp F` is $C^m$. -/
theorem contDiff_biotSavartOp {m : WithTop ℕ∞} {n : ℕ∞} {F : Vec3 → Vec3}
    (hF : ContDiff ℝ n F) (hc : HasCompactSupport F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (biotSavartOp F) :=
  (contDiff_coulombPotential3D hF hc).vecCurl hmn

/-- For every $C^2$ compactly supported field $F$, `biotSavartOp F` is divergence-free. -/
theorem spatialDiv_biotSavartOp_eq_zero {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (x : Vec3) :
    spatialDiv (biotSavartOp F) x = 0 :=
  spatialDiv_vecCurl_eq_zero (contDiff_coulombPotential3D hF hc) x

/-- For every $C^2$ compactly supported divergence-free field $w$, the curl of `biotSavartOp w`
recovers $w$. -/
theorem vecCurl_biotSavartOp_of_spatialDiv_eq_zero {w : Vec3 → Vec3}
    (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (hdiv : ∀ x, spatialDiv w x = 0)
    (x : Vec3) :
    vecCurl (biotSavartOp w) x = w x := by
  let u := coulombPotential3D w
  have hu : ContDiff ℝ 2 u := contDiff_coulombPotential3D hw hc
  have hdiv_u : ∀ y, spatialDiv u y = 0 := fun y ↦ by
    rw [spatialDiv_coulombPotential3D (hw.of_le (by norm_num)) hc y,
      show spatialDiv w = 0 from funext hdiv, coulombPotential3D_zero, Pi.zero_apply]
  have hlap : Δ u x = -w x := congr_fun (laplacian_coulombPotential3D hw hc) x
  have hneg : Δ u x = -vecCurl (vecCurl u) x := laplacian_eq_neg_vecCurl_vecCurl hu hdiv_u x
  rw [biotSavartOp_def]
  exact neg_inj.mp (hneg.symm.trans hlap)

/-- Decay at infinity of `biotSavartOp F`: for every continuous compactly supported vector field
$F : \mathbb{R}^3 \to \mathbb{R}^3$, `biotSavartOp F x → 0` as `‖x‖ → ∞` (with rate
$O(\|x\|^{-2})$ via `norm_fderiv_coulombPotential3D_le`). -/
theorem tendsto_biotSavartOp_cocompact {F : Vec3 → Vec3}
    (hF : Continuous F) (hc : HasCompactSupport F) :
    Tendsto (biotSavartOp F) (cocompact Vec3) (𝓝 0) := by
  have hcoord : ∀ j : Fin 3,
      (fun y ↦ coulombPotential3D F y j) = coulombPotential3D (fun y ↦ F y j) := fun j ↦
    funext fun y ↦ coulombPotential3D_comp_clm (proj j : Vec3 →L[ℝ] ℝ) hF hc y
  have hterm : ∀ j i : Fin 3,
      Tendsto (fun x : Vec3 ↦ fderiv ℝ (fun y ↦ coulombPotential3D F y j) x (single i 1))
        (cocompact Vec3) (𝓝 0) := fun j i ↦ by
    rw [hcoord j]
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ (single i 1)).continuous.tendsto 0).comp
        (tendsto_fderiv_coulombPotential3D_cocompact ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp hF)
          (hc.comp_left (map_zero (proj j : Vec3 →L[ℝ] ℝ))))
  refine tendsto_vec3_zero fun m ↦ ?_
  rw [show (fun x : Vec3 ↦ biotSavartOp F x m) = fun x ↦
      fderiv ℝ (fun y ↦ coulombPotential3D F y (curlIndexPair m).2) x
        (single (curlIndexPair m).1 1) -
      fderiv ℝ (fun y ↦ coulombPotential3D F y (curlIndexPair m).1) x
        (single (curlIndexPair m).2 1) from
    funext fun x ↦ by rw [biotSavartOp_apply, vecCurl_apply]]
  simpa using (hterm (curlIndexPair m).2 (curlIndexPair m).1).sub
    (hterm (curlIndexPair m).1 (curlIndexPair m).2)

/-- Translation invariance of `biotSavartOp`. -/
theorem biotSavartOp_translate (w : Vec3 → Vec3) (a x : Vec3) :
    biotSavartOp (fun y ↦ w (y + a)) x = biotSavartOp w (x + a) := by
  rw [biotSavartOp_apply, biotSavartOp_apply,
    show coulombPotential3D (fun y ↦ w (y + a)) = fun y ↦ coulombPotential3D w (y + a) from
      funext fun y ↦ coulombPotential3D_translate w a y, vecCurl_translate]

/-- Translation invariance of `iteratedVecCurl`. -/
theorem iteratedVecCurl_translate (k : ℕ) (w : Vec3 → Vec3) (a x : Vec3) :
    iteratedVecCurl k (fun y ↦ w (y + a)) x = iteratedVecCurl k w (x + a) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedVecCurl_succ, iteratedVecCurl_succ,
      show iteratedVecCurl k (fun y ↦ w (y + a)) = fun y ↦ iteratedVecCurl k w (y + a) from
        funext fun y ↦ ih y, vecCurl_translate]

/-- Translation invariance of `iteratedBiotSavartOp`. -/
theorem iteratedBiotSavartOp_translate (k : ℕ) (w : Vec3 → Vec3) (a x : Vec3) :
    iteratedBiotSavartOp k (fun y ↦ w (y + a)) x = iteratedBiotSavartOp k w (x + a) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedBiotSavartOp_succ, iteratedBiotSavartOp_succ,
      show iteratedBiotSavartOp k (fun y ↦ w (y + a)) =
        fun y ↦ iteratedBiotSavartOp k w (y + a) from funext fun y ↦ ih y,
      biotSavartOp_translate]

/-- **Three-dimensional Helmholtz–Hodge decomposition.** Every $C^2$ compactly supported vector
field $F : \mathbb{R}^3 \to \mathbb{R}^3$ decomposes pointwise into an irrotational gradient part
and a solenoidal curl part:
$$F(x) = -\nabla\bigl(G_3 \star (\mathrm{div}\,F)\bigr)(x) +
  \mathrm{curl}\bigl(G_3 \star (\mathrm{curl}\,F)\bigr)(x).$$ -/
theorem helmholtz_decomposition_three {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (x : Vec3) :
    F x = -∇ (helmholtzScalarPotential F) x + vecCurl (helmholtzVectorPotential F) x := by
  let u := coulombPotential3D F
  have hu : ContDiff ℝ 2 u := contDiff_coulombPotential3D hF hc
  have hlap : Δ u x = -F x := congr_fun (laplacian_coulombPotential3D hF hc) x
  have hid := laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl hu x
  have hdiv : spatialDiv u = helmholtzScalarPotential F :=
    funext fun y ↦ spatialDiv_coulombPotential3D (hF.of_le (by norm_num)) hc y
  have hcurl : vecCurl u = helmholtzVectorPotential F :=
    funext fun y ↦ vecCurl_coulombPotential3D (hF.of_le (by norm_num)) hc y
  rw [hdiv, hcurl] at hid
  have heq : -F x = ∇ (helmholtzScalarPotential F) x - vecCurl (helmholtzVectorPotential F) x :=
    hlap.symm.trans hid
  calc F x = -(-F x) := (neg_neg _).symm
    _ = -(∇ (helmholtzScalarPotential F) x - vecCurl (helmholtzVectorPotential F) x) :=
        congr_arg Neg.neg heq
    _ = -∇ (helmholtzScalarPotential F) x + vecCurl (helmholtzVectorPotential F) x := by abel

/-- For every compactly supported $C^4$ scalar potential $\psi : \mathbb{R}^3 \to \mathbb{R}$,
$\Phi_{\nabla \psi} = G_3 \star (\mathrm{div}(\nabla \psi)) = G_3 \star (\Delta \psi) = -\psi$. -/
theorem helmholtzScalarPotential_gradient_eq_neg {ψ : Vec3 → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hcs : HasCompactSupport ψ) :
    helmholtzScalarPotential (∇ ψ) = -ψ := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hdiv : spatialDiv (∇ ψ) = Δ ψ := funext fun x ↦ spatialDiv_gradient_eq_laplacian hψ2 x
  have hneg_tend : Tendsto (-ψ) (cocompact Vec3) (𝓝 0) :=
    tendsto_const_nhds.congr' <| Filter.eventually_of_mem
      (Filter.mem_cocompact.mpr ⟨tsupport (-ψ), hcs.neg.isCompact, fun _ hx ↦ hx⟩)
      fun _ hy ↦ (image_eq_zero_of_notMem_tsupport hy).symm
  rw [helmholtzScalarPotential_def, hdiv]
  exact (eq_coulombPotential3D_of_laplacian_eq_neg
    (hψ.laplacian (by norm_num)) hcs.laplacian hψ2.neg laplacian_neg hneg_tend).symm

/-- Exact sign characterization for the 3D Helmholtz–Hodge decomposition: for a compactly supported
$C^3$ vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$, $F = +\nabla \Phi_F + \mathrm{curl}\,A_F$
everywhere on $\mathbb{R}^3$ if and only if $\mathrm{div}\,F = 0$ everywhere. -/
theorem forall_eq_pos_grad_add_curl_iff {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 3 F) (hc : HasCompactSupport F) :
    (∀ x, F x = ∇ (helmholtzScalarPotential F) x + vecCurl (helmholtzVectorPotential F) x) ↔
      (∀ x, spatialDiv F x = 0) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  constructor
  · intro hpos x
    have hgrad0 : ∇ (helmholtzScalarPotential F) = 0 := by
      ext y i
      have hsub : -∇ (helmholtzScalarPotential F) y = ∇ (helmholtzScalarPotential F) y :=
        add_right_cancel ((helmholtz_decomposition_three hF2 hc y).symm.trans (hpos y))
      have : ∇ (helmholtzScalarPotential F) y i = 0 := by
        have := congr_arg (fun v : Vec3 ↦ v i) hsub; simp only [PiLp.neg_apply] at this; linarith
      simp [this]
    have hdiv2 : ContDiff ℝ 2 (spatialDiv F) := hF.spatialDiv (by norm_num)
    have hpot2 : ContDiff ℝ 2 (helmholtzScalarPotential F) := by
      rw [helmholtzScalarPotential_def]; exact contDiff_coulombPotential3D hdiv2 hc.spatialDiv
    have hlap : Δ (helmholtzScalarPotential F) x = -spatialDiv F x := by
      rw [helmholtzScalarPotential_def]
      exact congr_fun (laplacian_coulombPotential3D hdiv2 hc.spatialDiv) x
    have hzero : Δ (helmholtzScalarPotential F) x = 0 := by
      rw [← spatialDiv_gradient_eq_laplacian hpot2 x, hgrad0, spatialDiv_zero]
    linarith
  · intro hdiv x
    have hdec := helmholtz_decomposition_three hF2 hc x
    rw [show helmholtzScalarPotential F = 0 by
      rw [helmholtzScalarPotential_def, show spatialDiv F = 0 from funext hdiv,
        coulombPotential3D_zero]] at hdec ⊢
    simpa [show ∇ (0 : Vec3 → ℝ) x = 0 by simp] using hdec

/-- Any compactly supported $C^3$ field $F : \mathbb{R}^3 \to \mathbb{R}^3$ whose divergence does
not vanish identically fails the positive-sign Helmholtz–Hodge formula at some point. -/
theorem exists_ne_pos_grad_add_curl_of_spatialDiv_ne_zero {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 3 F) (hc : HasCompactSupport F) {x : Vec3} (hx : spatialDiv F x ≠ 0) :
    ∃ y, F y ≠ ∇ (helmholtzScalarPotential F) y + vecCurl (helmholtzVectorPotential F) y := by
  by_contra h; push Not at h
  exact hx ((forall_eq_pos_grad_add_curl_iff hF hc).mp h x)

/-- **Biot–Savart recovery for compactly supported solenoidal fields.** If
$F \in C^2_c(\mathbb{R}^3; \mathbb{R}^3)$ is divergence-free, then
$\mathcal{B}(\mathrm{curl}\,F) = F$. -/
theorem biotSavartOp_vecCurl_eq_self_of_hasCompactSupport {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (hdiv : ∀ x, spatialDiv F x = 0)
    (x : Vec3) :
    biotSavartOp (vecCurl F) x = F x := by
  have hdec := helmholtz_decomposition_three hF hc x
  rw [show helmholtzScalarPotential F = 0 by
    rw [helmholtzScalarPotential_def, show spatialDiv F = 0 from funext hdiv,
      coulombPotential3D_zero]] at hdec
  have hg0 : ∇ (0 : Vec3 → ℝ) x = 0 := by simp
  rw [hg0, neg_zero, zero_add, helmholtzVectorPotential_def] at hdec
  exact hdec.symm

/-- **Biot–Savart recovery for $L^q$ solenoidal fields without compact velocity support.** Let
$v \in C^3(\mathbb{R}^3; \mathbb{R}^3) \cap L^q(\mathbb{R}^3; \mathbb{R}^3)$ ($1 \le q < \infty$)
satisfy $\mathrm{div}\,v = 0$ and have compactly supported vorticity $w = \mathrm{curl}\,v$. Then
$v - \mathcal{B}(\mathrm{curl}\,v) = 0$ identically on $\mathbb{R}^3$. -/
theorem sub_biotSavartOp_vecCurl_eq_zero_of_memLp {v : Vec3 → Vec3} {q : ENNReal}
    (hv : ContDiff ℝ 3 v) (hdiv : ∀ x, spatialDiv v x = 0)
    (hvq : MemLp v q volume) (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤)
    (hcs : HasCompactSupport (vecCurl v)) (x : Vec3) :
    v x - biotSavartOp (vecCurl v) x = 0 := by
  let vort := vecCurl v
  let b := biotSavartOp vort
  let h := v - b
  have hvort2 : ContDiff ℝ 2 vort := hv.vecCurl (by norm_num)
  have hb1 : ContDiff ℝ 1 b := contDiff_biotSavartOp hvort2 hcs (by norm_num)
  have hh1 : ContDiff ℝ 1 h := (hv.of_le (by norm_num)).sub hb1
  have hdiv_vort : ∀ y, spatialDiv vort y = 0 :=
    spatialDiv_vecCurl_eq_zero (hv.of_le (by norm_num))
  have hdiv_h : ∀ y, spatialDiv h y = 0 := fun y ↦ by
    rw [spatialDiv_sub ((hv.differentiable (by norm_num)) y) (hb1.differentiable one_ne_zero y),
      hdiv y, spatialDiv_biotSavartOp_eq_zero hvort2 hcs y, sub_zero]
  have hcurl_h : ∀ y, vecCurl h y = 0 := fun y ↦ by
    rw [vecCurl_sub ((hv.differentiable (by norm_num)) y) (hb1.differentiable one_ne_zero y),
      vecCurl_biotSavartOp_of_spatialDiv_eq_zero hvort2 hcs hdiv_vort y, sub_self]
  have hweak : TauCeti.WeaklyHarmonicOn volume (⊤ : Opens Vec3) h :=
    weaklyHarmonicOn_top_of_divFree_of_curlFree
      (isDistributionalDivFreeOn_univ_of_spatialDiv_eq_zero hh1 hdiv_h)
      (isDistributionalCurlFreeOn_univ_of_vecCurl_eq_zero hh1 hcurl_h)
  obtain ⟨w, hw_harm, hhw_ae⟩ := hweak.exists_harmonicOnNhd_ae_eq
  have hw_univ : HarmonicOnNhd w univ := by simpa [Opens.coe_top] using hw_harm
  have hhw : h = w := Measure.eq_of_ae_eq (by simpa [Opens.coe_top] using hhw_ae)
    hh1.continuous (continuousOn_univ.mp hw_univ.continuousOn)
  have hv_tend : Tendsto v (cocompact Vec3) (𝓝 0) := by
    refine tendsto_vec3_zero fun i ↦ ?_
    have hvi : ContDiff ℝ 2 (fun y ↦ v y i) :=
      (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (hv.of_le (by norm_num))
    have hlap_cs : HasCompactSupport (Δ v) := by
      rw [show Δ v = -vecCurl vort from
        funext fun y ↦ laplacian_eq_neg_vecCurl_vecCurl (hv.of_le (by norm_num)) hdiv y]
      exact hcs.vecCurl.neg
    have hΔ_ev : ∀ᶠ y in cocompact Vec3, |Δ (fun z ↦ v z i) y| ≤ 0 := by
      filter_upwards [Filter.mem_cocompact.mpr ⟨tsupport (Δ v), hlap_cs.isCompact,
        fun y hy ↦ hy⟩] with y hy
      have hclm := ((hv.of_le (by norm_num)).contDiffAt (x := y)).laplacian_CLM_comp_left
        (l := (proj i : Vec3 →L[ℝ] ℝ))
      rw [show (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ v) = fun z ↦ v z i from rfl] at hclm
      rw [hclm, Function.comp_apply, image_eq_zero_of_notMem_tsupport hy, map_zero, abs_zero]
    exact TauCeti.tendsto_cocompact_of_memLp_of_abs_laplacian_le (K := 0)
      (.of_forall fun _ ↦ hvi.contDiffAt) ((proj i : Vec3 →L[ℝ] ℝ).comp_memLp' hvq) hq1 hqtop hΔ_ev
  have hh_tend : Tendsto h (cocompact Vec3) (𝓝 0) := by
    have hsub := hv_tend.sub (tendsto_biotSavartOp_cocompact hvort2.continuous hcs)
    rwa [sub_zero] at hsub
  exact congr_fun (hhw.trans (hw_univ.eq_zero_of_tendsto_cocompact (hhw ▸ hh_tend))) x

/-- Solenoidal Biot–Savart recovery in $L^q$: for $v \in C^3(\mathbb{R}^3; \mathbb{R}^3) \cap
L^q(\mathbb{R}^3; \mathbb{R}^3)$ ($1 \le q < \infty$) with $\mathrm{div}\,v = 0$ and compactly
supported $\mathrm{curl}\,v$, $\mathcal{B}(\mathrm{curl}\,v)(x) = v(x)$. -/
theorem biotSavartOp_vecCurl_eq_self_of_memLp {v : Vec3 → Vec3} {q : ENNReal}
    (hv : ContDiff ℝ 3 v) (hdiv : ∀ x, spatialDiv v x = 0)
    (hvq : MemLp v q volume) (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤)
    (hcs : HasCompactSupport (vecCurl v)) (x : Vec3) :
    biotSavartOp (vecCurl v) x = v x :=
  (sub_eq_zero.mp (sub_biotSavartOp_vecCurl_eq_zero_of_memLp hv hdiv hvq hq1 hqtop hcs x)).symm

/-- **Iterated Biot–Savart recovery (compactly supported case).** For any $k \in \mathbb{N}$ and
any divergence-free $F \in C^{k+1}_c(\mathbb{R}^3; \mathbb{R}^3)$,
$\mathcal{B}^k(\mathrm{curl}^k F) = F$. -/
theorem iteratedBiotSavartOp_iteratedVecCurl_eq_self {k : ℕ} {F : Vec3 → Vec3}
    (hF : ContDiff ℝ (k + 1 : ℕ) F) (hc : HasCompactSupport F)
    (hdiv : ∀ x, spatialDiv F x = 0) :
    iteratedBiotSavartOp k (iteratedVecCurl k F) = F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_cast; omega)
    rw [iteratedVecCurl_succ_right, iteratedBiotSavartOp_succ,
      ih (hF.vecCurl (by norm_cast)) hc.vecCurl (spatialDiv_vecCurl_eq_zero hF2)]
    exact funext fun x ↦ biotSavartOp_vecCurl_eq_self_of_hasCompactSupport hF2 hc hdiv x

/-- **Iterated Biot–Savart recovery ($L^q$ case).** For $k \ge 1$ and $v \in C^{k+2}(\mathbb{R}^3;
\mathbb{R}^3) \cap L^q(\mathbb{R}^3; \mathbb{R}^3)$ ($1 \le q < \infty$) with $\mathrm{div}\,v = 0$
and compactly supported $\mathrm{curl}\,v$, $\mathcal{B}^k(\mathrm{curl}^k v) = v$. -/
theorem iteratedBiotSavartOp_iteratedVecCurl_eq_self_of_memLp {k : ℕ} (hk : 1 ≤ k)
    {v : Vec3 → Vec3} {q : ENNReal} (hv : ContDiff ℝ (k + 2 : ℕ) v)
    (hdiv : ∀ x, spatialDiv v x = 0) (hvq : MemLp v q volume)
    (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤) (hcs : HasCompactSupport (vecCurl v)) :
    iteratedBiotSavartOp k (iteratedVecCurl k v) = v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hv3 : ContDiff ℝ 3 v := hv.of_le (by norm_cast; omega)
  have hdiv_vort : ∀ x, spatialDiv (vecCurl v) x = 0 :=
    spatialDiv_vecCurl_eq_zero (hv3.of_le (by norm_num))
  rw [iteratedVecCurl_succ_right, iteratedBiotSavartOp_succ,
    iteratedBiotSavartOp_iteratedVecCurl_eq_self (hv.vecCurl (by norm_cast; omega)) hcs hdiv_vort]
  exact funext fun x ↦ biotSavartOp_vecCurl_eq_self_of_memLp hv3 hdiv hvq hq1 hqtop hcs x

/-- For every compactly supported divergence-free $C^{k+1}$ field $F : \mathbb{R}^3 \to
\mathbb{R}^3$, $\mathcal{B}^{k+1}(\mathrm{curl}^k F) = \mathcal{B}(F)$. -/
theorem iteratedBiotSavartOp_succ_iteratedVecCurl_eq_biotSavartOp {k : ℕ} {F : Vec3 → Vec3}
    (hF : ContDiff ℝ (k + 1 : ℕ) F) (hc : HasCompactSupport F)
    (hdiv : ∀ x, spatialDiv F x = 0) :
    iteratedBiotSavartOp (k + 1) (iteratedVecCurl k F) = biotSavartOp F := by
  rw [iteratedBiotSavartOp_succ, iteratedBiotSavartOp_iteratedVecCurl_eq_self hF hc hdiv]

/-- Any compactly supported divergence-free $C^2$ field $F$ with $\mathrm{curl}\,F \ne F$ satisfies
$\mathcal{B}(F) \ne F$. -/
theorem exists_ne_biotSavartOp_of_vecCurl_ne {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (hdiv : ∀ x, spatialDiv F x = 0)
    {x : Vec3} (hx : vecCurl F x ≠ F x) :
    ∃ y, F y ≠ biotSavartOp F y := by
  by_contra h; push Not at h
  exact hx (by
    calc vecCurl F x = vecCurl (biotSavartOp F) x := by rw [← funext h]
      _ = F x := vecCurl_biotSavartOp_of_spatialDiv_eq_zero hF hc hdiv x)

end HelmholtzBiotSavart

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for `coulombPotential3D`: there exists a smooth compactly supported scalar
function $\eta : \mathbb{R}^3 \to \mathbb{R}$ with nontrivial 3D Coulomb potential. -/
theorem exists_nontrivial_coulombPotential3D :
    ∃ η : Vec3 → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ coulombPotential3D η ≠ 0 := by
  let η : ContDiffBump (0 : Vec3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨η, η.contDiff, η.hasCompactSupport, fun h0 ↦ ?_⟩
  have hlap := congr_fun (laplacian_coulombPotential3D η.contDiff η.hasCompactSupport) 0
  rw [h0] at hlap; change Δ (fun _ : Vec3 ↦ (0 : ℝ)) 0 = _ at hlap
  rw [congr_fun (laplacian_const (c := (0 : ℝ))) 0, Pi.neg_apply,
    η.one_of_mem_closedBall (mem_closedBall_self (by norm_num))] at hlap
  norm_num at hlap

/-- Non-vacuity witness for `biotSavartOp` and solenoidal recovery: there exists a smooth compactly
supported divergence-free vector field $F$ whose vorticity $\mathrm{curl}\,F$ is smooth, compactly
supported, and satisfies $\mathcal{B}(\mathrm{curl}\,F) = F \ne 0$. -/
theorem exists_nontrivial_biotSavartOp :
    ∃ F : Vec3 → Vec3, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x, spatialDiv F x = 0) ∧ biotSavartOp (vecCurl F) = F ∧ F ≠ 0 := by
  let η : ContDiffBump (0 : Vec3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let e2 : ℝ →L[ℝ] Vec3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (single 2 1)
  let A : Vec3 → Vec3 := fun x ↦ e2 (η x)
  have hA_cd : ContDiff ℝ ∞ A := e2.contDiff.comp η.contDiff
  have hA_cs : HasCompactSupport A := η.hasCompactSupport.comp_left (map_zero e2)
  let F : Vec3 → Vec3 := vecCurl A
  have hF_cd : ContDiff ℝ ∞ F := hA_cd.vecCurl (by simp)
  have hF_cs : HasCompactSupport F := hA_cs.vecCurl
  have hF_div : ∀ x, spatialDiv F x = 0 := spatialDiv_vecCurl_eq_zero (hA_cd.of_le (by simp))
  refine ⟨F, hF_cd, hF_cs, hF_div, funext fun x ↦
    biotSavartOp_vecCurl_eq_self_of_hasCompactSupport (hF_cd.of_le (by simp)) hF_cs hF_div x,
    fun hF0 ↦ ?_⟩
  let e1 : Vec3 := single 1 1
  let g : ℝ → ℝ := fun t ↦ η (t • e1)
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (fderiv ℝ (η : Vec3 → ℝ) (t • e1) e1) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • e1) e1 t := by
      simpa using (hasDerivAt_id t).smul_const e1
    have hd := ((η.contDiff (n := 1)).differentiable one_ne_zero (t • e1)).hasFDerivAt
    have hcomp : ((η : Vec3 → ℝ) ∘ fun s : ℝ ↦ s • e1) = g := rfl
    rw [← hcomp]; exact hd.comp_hasDerivAt t hline
  have hg_deriv : ∀ t : ℝ, deriv g t = 0 := fun t ↦ by
    rw [(hg_hasDeriv t).deriv]
    have h0 := congr_arg (fun v : Vec3 ↦ v 0) (congr_fun hF0 (t • e1))
    have hF0_val : F (t • e1) 0 = fderiv ℝ (η : Vec3 → ℝ) (t • e1) e1 := by
      rw [show F (t • e1) 0 = vecCurl A (t • e1) 0 from rfl, vecCurl_apply, curlIndexPair_zero,
        show (fun y ↦ A y 2) = η from funext fun y ↦ by simp [A, e2],
        show (fun y ↦ A y 1) = fun _ ↦ 0 from funext fun y ↦ by simp [A, e2]]
      simp [e1]
    exact hF0_val.symm.trans (by simpa using h0)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg_hasDeriv t).differentiableAt) hg_deriv 0 2
  have h0_eq : g 0 = 1 := by
    simpa [g] using η.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have h2_eq : g 2 = 0 := η.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [e1]; rw [PiLp.norm_single]; norm_num [η])
  linarith

end Witnesses

end PaperLib.PDE

end
