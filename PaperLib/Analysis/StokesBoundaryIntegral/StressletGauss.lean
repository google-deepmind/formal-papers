/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesBoundaryIntegral.GaussGreenC1
public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Three-Dimensional Stokeslet, Stresslet Kernel, and Stresslet Gauss Identity

This module develops the coordinate kernels of three-dimensional Stokes boundary integral theory,
the Cauchy stress tensor of the three-dimensional fundamental Stokeslet, the divergence-free
property of the stresslet kernel, and the three-dimensional stresslet Gauss identity on bounded
$C^{1,0}$ and $C^{2,0}$ domains:

1. **Stokeslet matrix, stresslet tensor, solid-angle weight, and Newtonian Cauchy stress**:
   defines `TauCeti.PDE.stokesletMatrix`, `TauCeti.PDE.stressletTensor`,
   `TauCeti.PDE.stokesSolidAngleWeight`, and `TauCeti.PDE.newtonianCauchyStress`, establishes
   their symmetry and totalization properties, links `stokesletMatrix` to `stokesletVel 3 ν`,
   and proves that the Newtonian Cauchy stress of the three-dimensional Stokeslet equals
   $(8\pi)^{-1} \sum_j T_{ijk}(y, x) b_j$ away from the pole
   (`newtonianCauchyStress_stokeslet_eq_stressletTensor`).
2. **Stresslet column vector field, smoothness, divergence-free identity, and sphere integrals**:
   defines `TauCeti.PDE.stressletColVec`, proves $C^\infty$ smoothness and
   $\mathrm{div}_x\,T_{ij\cdot}(y, x) = 0$ on $\mathbb{R}^3 \setminus \{y\}$, and evaluates the
   exact unit-sphere coordinate tensor integral (`integral_frontier_ball_coord_mul`) and the
   exact sphere stresslet flux (`integral_frontier_ball_stresslet`).
3. **Three-dimensional stresslet Gauss identity and stresslet subtraction formula**:
   proves that on bounded $C^{1,0}$ domains the stresslet boundary flux equals $0$ outside
   $\overline{\Omega}$ (`IsBoundedCkHolderDomain.integral_stresslet_eq_of_notMem_closure`) and
   $8\pi \delta_{ij}$ inside $\Omega$ (`IsBoundedCkHolderDomain.integral_stresslet_eq_of_mem`),
   establishes surface integrability on $\partial\Omega$ for bounded $C^{2,0}$ domains via the
   quadratic normal-chord bound (`IsBoundedCkHolderDomain.integrable_stresslet_frontier`), proves
   the boundary jump value $4\pi \delta_{ij}$ via smooth radial excision, tangent-aligned charts,
   and antipodal odd symmetry (`IsBoundedCkHolderDomain.integral_stresslet_eq_solidAngleWeight`),
   and deduces the exact stresslet subtraction identities
   (`IsBoundedCkHolderDomain.integral_stresslet_sub_eq` and
   `IsBoundedCkHolderDomain.integral_stresslet_sub_frontier_eq`).

## Main declarations

* `TauCeti.PDE.stokesletMatrix`, `stokesletMatrix_comm`, `stokesletMatrix_swap`,
  `sum_stokesletMatrix_mul`.
* `TauCeti.PDE.stressletTensor`, `stressletTensor_comm_left`, `stressletTensor_comm_right`,
  `stressletTensor_comm_outer`, `stressletTensor_cycle`, `stressletTensor_swap`.
* `TauCeti.PDE.stokesSolidAngleWeight`, `stokesSolidAngleWeight_of_mem`,
  `stokesSolidAngleWeight_of_mem_frontier`, `stokesSolidAngleWeight_of_notMem_closure`.
* `TauCeti.PDE.newtonianCauchyStress`, `newtonianCauchyStress_stokeslet_eq_stressletTensor`.
* `TauCeti.PDE.stressletColVec`, `contDiffOn_stressletColVec`,
  `pointwiseDiv_stressletColVec_eq_zero`, `integral_frontier_ball_coord_mul`,
  `integral_frontier_ball_stresslet`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.integral_stresslet_eq_of_notMem_closure`,
  `integral_stresslet_eq_of_mem`, `integrable_stresslet_frontier`,
  `integral_stresslet_eq_solidAngleWeight`, `integral_stresslet_sub_eq`,
  `integral_stresslet_sub_frontier_eq`.

## References

* J. Thomas Beale, Christina Jones, Jillian Reale, Svetlana Tlupova, *A Novel Regularization for
  Higher Accuracy in the Solution of 3D Stokes Flow*, arXiv:2108.13330 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Stokeslet Matrix, Stresslet Tensor, Solid-Angle Weight, and Cauchy Stress -/

section KernelsAndStress

/-- Coordinate matrix $G_{ij}(y, x) = \frac{\delta_{ij}}{\|y - x\|} +
\frac{(y_i - x_i)(y_j - x_j)}{\|y - x\|^3}$ of the three-dimensional fundamental Stokeslet
(totalized to $0$ at $y = x$). -/
def stokesletMatrix (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) / ‖y - x‖ +
    ((y - x).ofLp i * (y - x).ofLp j) / ‖y - x‖ ^ 3

/-- Definitional unfolding of `stokesletMatrix`. -/
theorem stokesletMatrix_def (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletMatrix y x i j =
      (if i = j then 1 else 0) / ‖y - x‖ +
        ((y - x).ofLp i * (y - x).ofLp j) / ‖y - x‖ ^ 3 := by rfl

/-- On the diagonal $y = x$, `stokesletMatrix x x i j = 0`. -/
@[simp, grind =]
theorem stokesletMatrix_self (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletMatrix x x i j = 0 := by simp [stokesletMatrix_def]

/-- Index symmetry $G_{ij}(y, x) = G_{ji}(y, x)$ of the three-dimensional Stokeslet matrix. -/
theorem stokesletMatrix_comm (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletMatrix y x i j = stokesletMatrix y x j i := by
  simp only [stokesletMatrix_def, eq_comm (a := i) (b := j), mul_comm]

/-- Spatial swap symmetry $G_{ij}(x, y) = G_{ij}(y, x)$ of the three-dimensional Stokeslet matrix.
-/
theorem stokesletMatrix_swap (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletMatrix x y i j = stokesletMatrix y x i j := by
  have hsub : x - y = -(y - x) := (neg_sub y x).symm
  simp only [stokesletMatrix_def, hsub, norm_neg, PiLp.neg_apply, neg_mul_neg]

/-- Action of the Stokeslet matrix on a point force $b \in \mathbb{R}^3$ for $\nu \ne 0$:
$\sum_{j=1}^3 G_{ij}(y, x) b_j = 8 \pi \nu \, (\mathcal{U}^{\mathrm{St}}_{3, \nu}(b)(y - x))_i$.
-/
theorem sum_stokesletMatrix_mul {ν : ℝ} (hν : ν ≠ 0)
    (y x b : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ∑ j : Fin 3, stokesletMatrix y x i j * b.ofLp j =
      (8 * Real.pi * ν) * (stokesletVel 3 ν b (y - x)).ofLp i := by
  set r : EuclideanSpace ℝ (Fin 3) := y - x
  have hc : 8 * Real.pi * ν ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hν
  rw [stokesletVel_three, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hrpow : ‖r‖ ^ (-3 : ℝ) = (‖r‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg r), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hinner : ⟪r, b⟫_ℝ = ∑ j : Fin 3, r.ofLp j * b.ofLp j := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hsum1 : (∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) / ‖r‖) * b.ofLp j) =
      ‖r‖⁻¹ * b.ofLp i := by
    rw [Finset.sum_eq_single i]
    · simp [div_eq_mul_inv]
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum2 : (∑ j : Fin 3, ((r.ofLp i * r.ofLp j) / ‖r‖ ^ 3) * b.ofLp j) =
      ‖r‖ ^ (-3 : ℝ) * ⟪r, b⟫_ℝ * r.ofLp i := by
    rw [hrpow, hinner, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv]; ring
  simp only [stokesletMatrix_def, add_mul, Finset.sum_add_distrib]
  change (∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) / ‖r‖) * b.ofLp j) +
      (∑ j : Fin 3, ((r.ofLp i * r.ofLp j) / ‖r‖ ^ 3) * b.ofLp j) = _
  rw [hsum1, hsum2]

/-- Three-dimensional hydrodynamic stresslet tensor
$T_{ijk}(y, x) = -6 \frac{(y_i - x_i)(y_j - x_j)(y_k - x_k)}{\|y - x\|^5}$ (totalized to $0$ at
$y = x$). -/
def stressletTensor (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  -6 * (y - x).ofLp i * (y - x).ofLp j * (y - x).ofLp k / ‖y - x‖ ^ 5

/-- Definitional unfolding of `stressletTensor`. -/
theorem stressletTensor_def (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor y x i j k =
      -6 * (y - x).ofLp i * (y - x).ofLp j * (y - x).ofLp k / ‖y - x‖ ^ 5 := by rfl

/-- On the diagonal $y = x$, `stressletTensor x x i j k = 0`. -/
@[simp, grind =]
theorem stressletTensor_self (x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor x x i j k = 0 := by simp [stressletTensor_def]

/-- Symmetry $T_{ijk}(y, x) = T_{jik}(y, x)$ of the stresslet tensor in its first two indices. -/
theorem stressletTensor_comm_left (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor y x i j k = stressletTensor y x j i k := by
  simp only [stressletTensor_def]; ring

/-- Symmetry $T_{ijk}(y, x) = T_{ikj}(y, x)$ of the stresslet tensor in its last two indices. -/
theorem stressletTensor_comm_right (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor y x i j k = stressletTensor y x i k j := by
  simp only [stressletTensor_def]; ring

/-- Symmetry $T_{ijk}(y, x) = T_{kji}(y, x)$ of the stresslet tensor in its outer indices. -/
theorem stressletTensor_comm_outer (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor y x i j k = stressletTensor y x k j i := by
  simp only [stressletTensor_def]; ring

/-- Cyclic index symmetry $T_{ijk}(y, x) = T_{jki}(y, x)$ of the stresslet tensor. -/
theorem stressletTensor_cycle (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor y x i j k = stressletTensor y x j k i := by
  simp only [stressletTensor_def]; ring

/-- Antisymmetry $T_{ijk}(x, y) = -T_{ijk}(y, x)$ under swapping $x$ and $y$. -/
theorem stressletTensor_swap (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletTensor x y i j k = -stressletTensor y x i j k := by
  have hsub : x - y = -(y - x) := (neg_sub y x).symm
  simp only [stressletTensor_def, hsub, norm_neg, PiLp.neg_apply]; ring

/-- Three-dimensional Stokes double-layer jump weight $c_\Omega(y)$: equal to $8\pi$ for
$y \in \Omega$, $4\pi$ for $y \in \partial\Omega \setminus \Omega$, and $0$ otherwise. -/
def stokesSolidAngleWeight (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  @ite _ (y ∈ Ω) (Classical.propDecidable _) (8 * Real.pi)
    (@ite _ (y ∈ frontier Ω \ Ω) (Classical.propDecidable _) (4 * Real.pi) 0)

/-- Definitional unfolding of `stokesSolidAngleWeight`. -/
theorem stokesSolidAngleWeight_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesSolidAngleWeight Ω y =
      @ite _ (y ∈ Ω) (Classical.propDecidable _) (8 * Real.pi)
        (@ite _ (y ∈ frontier Ω \ Ω) (Classical.propDecidable _) (4 * Real.pi) 0) := by rfl

/-- At interior points $y \in \Omega$, `stokesSolidAngleWeight Ω y = 8 * Real.pi`. -/
theorem stokesSolidAngleWeight_of_mem {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Ω) :
    stokesSolidAngleWeight Ω y = 8 * Real.pi := by simp [stokesSolidAngleWeight_def, hy]

/-- At boundary points $y \in \partial\Omega \setminus \Omega$,
`stokesSolidAngleWeight Ω y = 4 * Real.pi`. -/
theorem stokesSolidAngleWeight_of_mem_frontier_diff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ frontier Ω \ Ω) :
    stokesSolidAngleWeight Ω y = 4 * Real.pi := by simp [stokesSolidAngleWeight_def, hy.1, hy.2]

/-- On an open domain $\Omega$, at every boundary point $y \in \partial\Omega$,
`stokesSolidAngleWeight Ω y = 4 * Real.pi`. -/
theorem stokesSolidAngleWeight_of_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ frontier Ω) :
    stokesSolidAngleWeight Ω y = 4 * Real.pi :=
  stokesSolidAngleWeight_of_mem_frontier_diff ⟨hy, by rw [hΩ.frontier_eq] at hy; exact hy.2⟩

/-- Outside the closure $\overline{\Omega}$, `stokesSolidAngleWeight Ω y = 0`. -/
theorem stokesSolidAngleWeight_of_notMem_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ closure Ω) :
    stokesSolidAngleWeight Ω y = 0 := by
  have hy1 : y ∉ Ω := fun h ↦ hy (subset_closure h)
  have hy2 : y ∉ frontier Ω := fun h ↦ hy (frontier_subset_closure h)
  simp [stokesSolidAngleWeight_def, hy1, hy2]

/-- On the complement $(\overline{\Omega})^c$, `stokesSolidAngleWeight Ω y = 0`. -/
theorem stokesSolidAngleWeight_of_mem_compl_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (closure Ω)ᶜ) :
    stokesSolidAngleWeight Ω y = 0 := stokesSolidAngleWeight_of_notMem_closure hy

/-- Newtonian Cauchy stress tensor component
$\sigma_{ik}(u, p)(y) = -p(y)\delta_{ik} + \mu(\partial_k u_i(y) + \partial_i u_k(y))$
in three-dimensional Euclidean coordinates. -/
def newtonianCauchyStress (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) : ℝ :=
  -p y * (if i = k then 1 else 0) +
    μ * ((fderiv ℝ u y (EuclideanSpace.single k 1)).ofLp i +
      (fderiv ℝ u y (EuclideanSpace.single i 1)).ofLp k)

/-- Definitional unfolding of `newtonianCauchyStress`. -/
theorem newtonianCauchyStress_def (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) :
    newtonianCauchyStress μ u p y i k =
      -p y * (if i = k then 1 else 0) +
        μ * ((fderiv ℝ u y (EuclideanSpace.single k 1)).ofLp i +
          (fderiv ℝ u y (EuclideanSpace.single i 1)).ofLp k) := by rfl

/-- Symmetry $\sigma_{ik}(u, p)(y) = \sigma_{ki}(u, p)(y)$ of the Newtonian Cauchy stress tensor.
-/
theorem newtonianCauchyStress_symm (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) :
    newtonianCauchyStress μ u p y i k = newtonianCauchyStress μ u p y k i := by
  simp only [newtonianCauchyStress_def, eq_comm (a := i) (b := k), add_comm]

private lemma fderiv_stokesletVel_three_ofLp (μ : ℝ) (b : EuclideanSpace ℝ (Fin 3))
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) (i k : Fin 3) :
    (fderiv ℝ (stokesletVel 3 μ b) r (EuclideanSpace.single k 1)).ofLp i =
      (8 * Real.pi * μ)⁻¹ *
        (-‖r‖⁻¹ ^ 3 * r.ofLp k * b.ofLp i -
          3 * ‖r‖⁻¹ ^ 5 * r.ofLp k * ⟪r, b⟫_ℝ * r.ofLp i +
          ‖r‖⁻¹ ^ 3 * b.ofLp k * r.ofLp i +
          ‖r‖⁻¹ ^ 3 * ⟪r, b⟫_ℝ * (if i = k then 1 else 0)) := by
  have hfn : stokesletVel 3 μ b =
      (8 * Real.pi * μ)⁻¹ •
        ((fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ) • b) +
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ (‖z‖ ^ (-3 : ℝ) * ⟪z, b⟫_ℝ) • z)) :=
    funext fun z ↦ by simp [stokesletVel_three, Real.rpow_neg_one]
  have h1 := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hr).smul_const b
  have h2a : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-3 : ℝ) * ⟪z, b⟫_ℝ)
      ((((-3 : ℝ) * ‖r‖ ^ ((-3 : ℝ) - 2) * ⟪r, b⟫_ℝ) • innerSL ℝ r) +
        ‖r‖ ^ (-3 : ℝ) • innerSL ℝ b) r := by
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3) hr).mul
      ((hasFDerivAt_id r).inner ℝ (hasFDerivAt_const b r))).congr_fderiv ?_
    ext v; simp [mul_comm, mul_left_comm, real_inner_comm, add_comm]
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (‖z‖ ^ (-3 : ℝ) * ⟪z, b⟫_ℝ) • z)
      (((((-3 : ℝ) * ‖r‖ ^ ((-3 : ℝ) - 2) * ⟪r, b⟫_ℝ) • innerSL ℝ r +
        ‖r‖ ^ (-3 : ℝ) • innerSL ℝ b).smulRight r) +
        (‖r‖ ^ (-3 : ℝ) * ⟪r, b⟫_ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) r := by
    refine (h2a.smul (hasFDerivAt_id r)).congr_fderiv ?_; ext v; simp [add_comm]
  have hrp3 : ‖r‖ ^ (-3 : ℝ) = ‖r‖⁻¹ ^ 3 := by
    rw [Real.rpow_neg (norm_nonneg r), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      inv_pow]
  have hrp12 : ‖r‖ ^ ((-1 : ℝ) - 2) = ‖r‖⁻¹ ^ 3 := by
    rw [show (-1 : ℝ) - 2 = -3 by norm_num]; exact hrp3
  have hrp32 : ‖r‖ ^ ((-3 : ℝ) - 2) = ‖r‖⁻¹ ^ 5 := by
    rw [show (-3 : ℝ) - 2 = -5 by norm_num, Real.rpow_neg (norm_nonneg r),
      show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
  rw [hfn, ((h1.add h2).const_smul ((8 * Real.pi * μ)⁻¹)).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, EuclideanSpace.inner_single_right, PiLp.single_apply, starRingEnd_apply,
    star_trivial, hrp12, hrp32, hrp3]
  ring

/-- **Newtonian Cauchy stress of the three-dimensional fundamental Stokeslet.** For $\mu \ne 0$,
$b \in \mathbb{R}^3$, and $y \ne x$,
$$\sigma_{ik}\bigl(\mathcal{U}^{\mathrm{St}}_{3, \mu}(b)(\cdot - x),
\mathcal{P}^{\mathrm{St}}_3(b)(\cdot - x)\bigr)(y)
= \frac{1}{8\pi} \sum_{j=1}^3 T_{ijk}(y, x) b_j.$$ -/
theorem newtonianCauchyStress_stokeslet_eq_stressletTensor {μ : ℝ} (hμ : μ ≠ 0)
    (b : EuclideanSpace ℝ (Fin 3)) {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (i k : Fin 3) :
    newtonianCauchyStress μ
        (fun z ↦ stokesletVel 3 μ b (z - x))
        (fun z ↦ stokesletPress 3 b (z - x)) y i k =
      (8 * Real.pi)⁻¹ * ∑ j : Fin 3, stressletTensor y x i j k * b.ofLp j := by
  set r : EuclideanSpace ℝ (Fin 3) := y - x
  have hr : r ≠ 0 := sub_ne_zero.mpr hyx
  have hshift : fderiv ℝ (fun z ↦ stokesletVel 3 μ b (z - x)) y =
      fderiv ℝ (stokesletVel 3 μ b) r := by
    have hdiff : DifferentiableAt ℝ (stokesletVel 3 μ b) r :=
      ((contDiffOn_stokesletVel 3 μ b).contDiffAt
        (isOpen_compl_singleton.mem_nhds hr)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun z ↦ stokesletVel 3 μ b (z - x))
        ((fderiv ℝ (stokesletVel 3 μ b) r).comp (ContinuousLinearMap.id ℝ _)) y :=
      hdiff.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_id]
  have hrp3 : ‖r‖ ^ (-3 : ℝ) = ‖r‖⁻¹ ^ 3 := by
    rw [Real.rpow_neg (norm_nonneg r), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      inv_pow]
  have hinner : ⟪r, b⟫_ℝ = ∑ j : Fin 3, r.ofLp j * b.ofLp j := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [newtonianCauchyStress_def, stokesletPress_three, hrp3, hshift,
    fderiv_stokesletVel_three_ofLp μ b hr i k, fderiv_stokesletVel_three_ofLp μ b hr k i,
    show (if k = i then (1 : ℝ) else 0) = if i = k then 1 else 0 by
      simp only [eq_comm (a := k) (b := i)]]
  have hstress_sum : ∑ j : Fin 3, stressletTensor y x i j k * b.ofLp j =
      -6 * ‖r‖⁻¹ ^ 5 * r.ofLp i * r.ofLp k * ⟪r, b⟫_ℝ := by
    rw [hinner, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [stressletTensor_def, div_eq_mul_inv, inv_pow]
    change (-6 * r.ofLp i * r.ofLp j * r.ofLp k * (‖r‖ ^ 5)⁻¹) * b.ofLp j = _; ring
  rw [hstress_sum]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

end KernelsAndStress

/-! ### 2. Stresslet Column Vector Field, Divergence-Free Property, and Sphere Integrals -/

section StressletVectorAndSpheres

/-- Column vector field $x \mapsto (T_{ij0}(y, x), T_{ij1}(y, x), T_{ij2}(y, x)) \in \mathbb{R}^3$
of the three-dimensional stresslet tensor with pole at $y$. -/
def stressletColVec (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦ stressletTensor y x i j k

/-- Definitional unfolding of `stressletColVec`. -/
theorem stressletColVec_def (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    stressletColVec y i j x = WithLp.toLp 2 fun k : Fin 3 ↦ stressletTensor y x i j k := by rfl

/-- Coordinate evaluation of `stressletColVec`. -/
@[simp, grind =]
theorem stressletColVec_ofLp_apply (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (stressletColVec y i j x).ofLp k = stressletTensor y x i j k := by rfl

/-- On the diagonal $x = y$, `stressletColVec x i j x = 0`. -/
@[simp, grind =]
theorem stressletColVec_self (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stressletColVec x i j x = 0 := by ext k; simp

/-- Index symmetry `stressletColVec y i j x = stressletColVec y j i x`. -/
theorem stressletColVec_comm (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    stressletColVec y i j x = stressletColVec y j i x := by
  ext k; exact stressletTensor_comm_left y x i j k

/-- Radial scalar-multiple representation of `stressletColVec`:
$T_{ij\cdot}(y, x) = \frac{-6(y_i - x_i)(y_j - x_j)}{\|y - x\|^5} (y - x)$. -/
theorem stressletColVec_eq_smul (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    stressletColVec y i j x =
      (-6 * (y - x).ofLp i * (y - x).ofLp j / ‖y - x‖ ^ 5) • (y - x) := by
  ext k; simp only [stressletColVec_ofLp_apply, stressletTensor_def, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma stressletColVec_eq_rpow_smul (y z : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stressletColVec y i j z =
      ((-6 : ℝ) * (y - z).ofLp i * (y - z).ofLp j * ‖y - z‖ ^ (-5 : ℝ)) • (y - z) := by
  rw [stressletColVec_eq_smul, div_eq_mul_inv, Real.rpow_neg (norm_nonneg (y - z)) (5 : ℝ),
    show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]

/-- Away from the pole $y$, `stressletColVec y i j` is $C^\infty$ on $\mathbb{R}^3 \setminus \{y\}$.
-/
theorem contDiffOn_stressletColVec (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (stressletColVec y i j) ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx
  have hxy : x ≠ y := mem_compl_singleton_iff.mp hx
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let piCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let pjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hsub_cd : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ y - z) x :=
    (contDiff_const.sub contDiff_id).contDiffAt
  have hci : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ piCLM (y - z)) x :=
    piCLM.contDiff.contDiffAt.comp x hsub_cd
  have hcj : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ pjCLM (y - z)) x :=
    pjCLM.contDiff.contDiffAt.comp x hsub_cd
  have hrpow : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖y - z‖ ^ (-5 : ℝ)) x :=
    ((contDiffAt_norm ℝ hyx).comp x hsub_cd).rpow_const_of_ne (norm_ne_zero_iff.mpr hyx)
  rw [show stressletColVec y i j = fun z ↦
      ((-6 : ℝ) * piCLM (y - z) * pjCLM (y - z) * ‖y - z‖ ^ (-5 : ℝ)) • (y - z) from
    funext fun z ↦ stressletColVec_eq_rpow_smul y z i j]
  exact (((contDiffAt_const.mul hci).mul hcj).mul hrpow |>.smul hsub_cd).contDiffWithinAt

/-- Away from the pole $y$, the stresslet column vector field is divergence-free:
$\mathrm{div}_x\,T_{ij\cdot}(y, x) = 0$ for $x \ne y$. -/
theorem pointwiseDiv_stressletColVec_eq_zero (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ y) :
    pointwiseDiv (stressletColVec y i j) x = 0 := by
  set r : EuclideanSpace ℝ (Fin 3) := y - x
  have hr : r ≠ 0 := sub_ne_zero.mpr hx.symm
  let piCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let pjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
  let ci : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ piCLM (y - z)
  let cj : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ pjCLM (y - z)
  let nr : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ‖y - z‖ ^ (-5 : ℝ)
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ -6 * ci z * cj z * nr z
  have hsub_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ y - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
    refine ((hasFDerivAt_const y x).sub (hasFDerivAt_id x)).congr_fderiv ?_; ext v; simp
  have hci_fd : HasFDerivAt ci (piCLM.comp (-ContinuousLinearMap.id ℝ _)) x :=
    piCLM.hasFDerivAt.comp x hsub_fd
  have hcj_fd : HasFDerivAt cj (pjCLM.comp (-ContinuousLinearMap.id ℝ _)) x :=
    pjCLM.hasFDerivAt.comp x hsub_fd
  have hnr_fd : HasFDerivAt nr ((((-5 : ℝ) * ‖r‖ ^ ((-5 : ℝ) - 2)) • innerSL ℝ r).comp
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) x :=
    (TauCeti.hasFDerivAt_norm_rpow_of_ne (-5) hr).comp (f := fun z ↦ y - z) x hsub_fd
  have hφ_fd : HasFDerivAt φ _ x := ((hci_fd.const_mul (-6 : ℝ)).mul hcj_fd).mul hnr_fd
  have hφ_r : fderiv ℝ φ x r = 3 * φ x := by
    rw [hφ_fd.fderiv]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.coe_id',
      ContinuousLinearMap.comp_apply, id_eq, innerSL_apply_apply, inner_neg_right,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    have hrp : ‖r‖ ^ ((-5 : ℝ) - 2) * ‖r‖ ^ 2 = ‖r‖ ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hr)]; ring_nf
    have hterm : (-5 : ℝ) * ‖r‖ ^ ((-5 : ℝ) - 2) * -(‖r‖ ^ 2) = 5 * ‖r‖ ^ (-5 : ℝ) := by
      calc (-5 : ℝ) * ‖r‖ ^ ((-5 : ℝ) - 2) * -(‖r‖ ^ 2)
          = 5 * (‖r‖ ^ ((-5 : ℝ) - 2) * ‖r‖ ^ 2) := by ring
        _ = 5 * ‖r‖ ^ (-5 : ℝ) := by rw [hrp]
    dsimp only [φ, ci, cj, nr, piCLM, pjCLM]; simp only [Pi.mul_apply]
    change -6 * r.ofLp i * r.ofLp j * ((-5 : ℝ) * ‖r‖ ^ ((-5 : ℝ) - 2) * -(‖r‖ ^ 2)) +
        ‖r‖ ^ (-5 : ℝ) * (-6 * r.ofLp i * -r.ofLp j + r.ofLp j * (-6 * -r.ofLp i)) =
      3 * (-6 * r.ofLp i * r.ofLp j * ‖r‖ ^ (-5 : ℝ))
    rw [hterm]; ring
  have hdiv_sub : pointwiseDiv (fun z : EuclideanSpace ℝ (Fin 3) ↦ y - z) x = -3 := by
    rw [pointwiseDiv_apply, hsub_fd.fderiv]; simp [LinearMap.trace_id]
  rw [show stressletColVec y i j = fun z ↦ φ z • (y - z) from
      funext fun z ↦ stressletColVec_eq_rpow_smul y z i j,
    pointwiseDiv_smul hφ_fd.differentiableAt hsub_fd.differentiableAt,
    inner_gradient_left, hφ_r, hdiv_sub]
  ring

/-- **Exact unit-sphere coordinate tensor integral in $\mathbb{R}^3$:**
$$\int_{\partial B(0, 1)} \omega_i \omega_j \, d\sigma(\omega) = \frac{4\pi}{3}\delta_{ij}.$$ -/
theorem integral_frontier_ball_coord_mul (i j : Fin 3) :
    ∫ x, x.ofLp i * x.ofLp j
        ∂(euclideanSurfaceMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      if i = j then 4 * Real.pi / 3 else 0 := by
  have hΩ := isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 3) le_rfl le_rfl
    zero_le_one zero_lt_one (0 : EuclideanSpace ℝ (Fin 3))
  let ej : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j 1
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ x.ofLp i • ej
  have hF_cd : ContDiffOn ℝ 1 F univ :=
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff (n := 1)).smul
      contDiff_const).contDiffOn
  have hdiv_F : ∀ x, pointwiseDiv F x = if i = j then 1 else 0 := fun x ↦ by
    have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    rw [pointwiseDiv_smul hfd.differentiableAt (differentiableAt_const ej), pointwiseDiv_const,
      mul_zero, add_zero, inner_gradient_left, hfd.fderiv]
    simp [ej, PiLp.single_apply, eq_comm (a := i) (b := j)]
  have hgg :=
    hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open isOpen_univ (subset_univ _) hF_cd
  simp_rw [hdiv_F] at hgg
  have hvol : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (if i = j then (1 : ℝ) else 0) = if i = j then 4 * Real.pi / 3 else 0 := by
    rw [setIntegral_const, Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]
    split_ifs <;> ring
  rw [hgg] at hvol
  rw [← hvol, euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
  refine integral_congr_ae (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx ↦ ?_)
  dsimp only; rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero] at hx
  rw [domainOutwardUnitNormal_ball (by norm_num : 2 ≤ 3) zero_lt_one 0 hx, inv_one, one_smul,
    sub_zero]
  simp [F, ej, real_inner_smul_left, EuclideanSpace.inner_single_left]

/-- **Exact sphere stresslet flux in $\mathbb{R}^3$:** for every center $y \in \mathbb{R}^3$ and
radius $R > 0$,
$$\int_{\partial B(y, R)} \langle T_{ij\cdot}(y, x), R^{-1}(x - y) \rangle \, d\sigma(x)
= 8\pi \delta_{ij}.$$ -/
theorem integral_frontier_ball_stresslet (y : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 < R) (i j : Fin 3) :
    ∫ x, ⟪stressletColVec y i j x, R⁻¹ • (x - y)⟫_ℝ
        ∂(euclideanSurfaceMeasure (Metric.ball y R)) =
      if i = j then 8 * Real.pi else 0 := by
  have hΩ := isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 3) le_rfl le_rfl
    zero_le_one hR y
  let ej : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j 1
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ ((6 / R ^ 3) * (x - y).ofLp i) • ej
  have hF_cd : ContDiffOn ℝ 1 F univ :=
    ((contDiff_const.mul
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff (n := 1) |>.comp
        (contDiff_id.sub contDiff_const))).smul contDiff_const).contDiffOn
  have hdiv_F : ∀ x, pointwiseDiv F x = (6 / R ^ 3) * (if i = j then 1 else 0) := fun x ↦ by
    have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (6 / R ^ 3) * (z - y).ofLp i)
        ((6 / R ^ 3) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)).const_mul (6 / R ^ 3))
    rw [pointwiseDiv_smul hfd.differentiableAt (differentiableAt_const ej), pointwiseDiv_const,
      mul_zero, add_zero, inner_gradient_left, hfd.fderiv]
    simp [ej, PiLp.single_apply, eq_comm (a := i) (b := j)]
  have hgg :=
    hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open isOpen_univ (subset_univ _) hF_cd
  simp_rw [hdiv_F] at hgg
  have hball_vol : volume (Metric.ball y R) = ENNReal.ofReal (R ^ 3 * (Real.pi * 4 / 3)) := by
    have himg :
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ y + z) '' Metric.ball 0 R = Metric.ball y R := by
      ext z; refine ⟨?_, fun hz ↦ ⟨z - y, by simpa [Metric.mem_ball, dist_eq_norm] using hz,
        add_sub_cancel y z⟩⟩
      rintro ⟨w, hw, rfl⟩; simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [← himg, ← euclideanHausdorffMeasure_eq_volume,
      (isometry_add_left y).euclideanHausdorffMeasure_image, euclideanHausdorffMeasure_eq_volume,
      EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have hvol : ∫ _ in Metric.ball y R, (6 / R ^ 3) * (if i = j then (1 : ℝ) else 0) =
      if i = j then 8 * Real.pi else 0 := by
    rw [setIntegral_const, Measure.real_def, hball_vol,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR.ne'
    split_ifs <;> · field_simp; ring
  rw [hgg] at hvol
  rw [← hvol, euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
  refine integral_congr_ae (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx ↦ ?_)
  dsimp only; rw [frontier_ball y hR.ne'] at hx
  rw [domainOutwardUnitNormal_ball (by norm_num : 2 ≤ 3) hR y hx]
  have hnorm : ‖x - y‖ = R := by rwa [mem_sphere, dist_eq_norm] at hx
  have hyx : y - x = -(x - y) := (neg_sub x y).symm
  rw [stressletColVec_eq_smul, hyx, norm_neg, hnorm, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left, real_inner_self_eq_norm_sq, hnorm]
  simp only [F, ej, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
  have hR0 : R ≠ 0 := hR.ne'; field_simp

end StressletVectorAndSpheres

/-! ### 3. Radial Cutoff and Stresslet Gauss Identity Away from and Inside $\Omega$ -/

section StressletInteriorAndExterior

private noncomputable def radialBumpUnit : ContDiffBump (0 : ℝ) := ⟨1, 4, zero_lt_one, by norm_num⟩

private def radialShellCutoff (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - radialBumpUnit (ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)

private lemma contDiff_radialShellCutoff (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    ContDiff ℝ ∞ (radialShellCutoff y ε) :=
  contDiff_const.sub (radialBumpUnit.contDiff.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))

private lemma radialShellCutoff_nonneg (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ radialShellCutoff y ε x := by
  dsimp [radialShellCutoff]; linarith [radialBumpUnit.le_one (x := ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)]

private lemma radialShellCutoff_le_one (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : radialShellCutoff y ε x ≤ 1 := by
  dsimp [radialShellCutoff]; linarith [radialBumpUnit.nonneg (x := ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)]

private lemma radialShellCutoff_eq_zero_of_le {y x : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hε : 0 < ε) (hx : ‖x - y‖ ≤ ε) : radialShellCutoff y ε x = 0 := by
  dsimp [radialShellCutoff]
  have hmem : ε⁻¹ ^ 2 * ‖x - y‖ ^ 2 ∈ closedBall (0 : ℝ) radialBumpUnit.rIn := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hm := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hε.le).mpr hx) (sq_nonneg ε⁻¹)
    have hc : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by field_simp
    change ε⁻¹ ^ 2 * ‖x - y‖ ^ 2 ≤ 1; linarith
  rw [radialBumpUnit.one_of_mem_closedBall hmem, sub_self]

private lemma radialShellCutoff_eq_one_of_ge {y x : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hε : 0 < ε) (hx : 2 * ε ≤ ‖x - y‖) : radialShellCutoff y ε x = 1 := by
  dsimp [radialShellCutoff]
  have hge : radialBumpUnit.rOut ≤ dist (ε⁻¹ ^ 2 * ‖x - y‖ ^ 2) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hm := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity : 0 ≤ 2 * ε) (norm_nonneg _)).mpr hx) (sq_nonneg ε⁻¹)
    have hc : ε⁻¹ ^ 2 * (2 * ε) ^ 2 = 4 := by field_simp; ring
    change 4 ≤ ε⁻¹ ^ 2 * ‖x - y‖ ^ 2; linarith
  rw [radialBumpUnit.zero_of_le_dist hge, sub_zero]

private lemma contDiff_radialShellCutoff_smul_stresslet (y : EuclideanSpace ℝ (Fin 3))
    {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ radialShellCutoff y ε x • stressletColVec y i j x) := by
  rw [contDiff_iff_contDiffAt]; intro x
  rcases eq_or_ne x y with rfl | hxy
  · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x hε] with z hz
    rw [mem_ball, dist_eq_norm] at hz; simp [radialShellCutoff_eq_zero_of_le hε hz.le]
  · exact (contDiff_radialShellCutoff y ε).contDiffAt.smul
      ((contDiffOn_stressletColVec y i j).contDiffAt (isOpen_compl_singleton.mem_nhds hxy))

private lemma pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_lt
    {y x : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 < ε) (hx : ‖x - y‖ < ε) (i j : Fin 3) :
    pointwiseDiv (fun z ↦ radialShellCutoff y ε z • stressletColVec y i j z) x = 0 := by
  have hev : (fun z ↦ radialShellCutoff y ε z • stressletColVec y i j z) =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])] with z hz
    rw [mem_ball, dist_eq_norm] at hz; simp [radialShellCutoff_eq_zero_of_le hε hz.le]
  rw [pointwiseDiv_apply, hev.fderiv_eq]; simp

private lemma pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_gt
    {y x : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 < ε) (hx : 2 * ε < ‖x - y‖) (i j : Fin 3) :
    pointwiseDiv (fun z ↦ radialShellCutoff y ε z • stressletColVec y i j z) x = 0 := by
  have hxy : x ≠ y := by intro h; rw [h, sub_self, norm_zero] at hx; linarith
  have hev : (fun z ↦ radialShellCutoff y ε z • stressletColVec y i j z) =ᶠ[𝓝 x]
      stressletColVec y i j := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (by
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm]; exact not_le.mpr hx)] with z hz
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
    simp [radialShellCutoff_eq_one_of_ge hε hz.le]
  rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply,
    pointwiseDiv_stressletColVec_eq_zero y i j hxy]

private lemma norm_pointwiseDiv_radialShellCutoff_smul_stresslet_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) {ε : ℝ} (_ : 0 < ε)
      (x : EuclideanSpace ℝ (Fin 3)),
      |pointwiseDiv (fun z ↦ radialShellCutoff y ε z • stressletColVec y i j z) x| ≤ C / ε ^ 3 := by
  obtain ⟨B, hB⟩ := (radialBumpUnit.hasCompactSupport.deriv).exists_bound_of_continuous
    ((radialBumpUnit.contDiff (n := 1)).continuous_deriv le_rfl)
  let B₀ : ℝ := max B 0
  refine ⟨24 * B₀, by positivity, fun y i j ε hε x ↦ ?_⟩
  by_cases hlt : ‖x - y‖ < ε
  · rw [pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_lt hε hlt, abs_zero]; positivity
  by_cases hgt : 2 * ε < ‖x - y‖
  · rw [pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_gt hε hgt, abs_zero]; positivity
  have hge : ε ≤ ‖x - y‖ := not_lt.mp hlt
  have hle : ‖x - y‖ ≤ 2 * ε := not_lt.mp hgt
  have hxy : x ≠ y := by intro h; rw [h, sub_self, norm_zero] at hge; linarith
  have hstress_diff : DifferentiableAt ℝ (stressletColVec y i j) x :=
    ((contDiffOn_stressletColVec y i j).contDiffAt
      (isOpen_compl_singleton.mem_nhds hxy)).differentiableAt (by simp)
  have hnsq_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ε⁻¹ ^ 2 * ‖z - y‖ ^ 2)
      ((ε⁻¹ ^ 2 * 2) • innerSL ℝ (x - y)) x := by
    refine (((hasFDerivAt_id x).sub_const y).norm_sq.const_mul (ε⁻¹ ^ 2)).congr_fderiv ?_
    ext v; simp [mul_assoc]
  have hη_fd : HasFDerivAt (radialShellCutoff y ε)
      ((-deriv radialBumpUnit (ε⁻¹ ^ 2 * ‖x - y‖ ^ 2) * ε⁻¹ ^ 2 * 2) • innerSL ℝ (x - y)) x := by
    have hc := ((radialBumpUnit.contDiff (n := 1)).differentiable one_ne_zero
      (x := ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x hnsq_fd
    refine ((hasFDerivAt_const (1 : ℝ) x).sub hc).congr_fderiv ?_; ext v; simp; ring
  rw [pointwiseDiv_smul hη_fd.differentiableAt hstress_diff,
    pointwiseDiv_stressletColVec_eq_zero y i j hxy, mul_zero, add_zero, inner_gradient_left,
    hη_fd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hstress_le : ‖stressletColVec y i j x‖ ≤ 6 / ε ^ 2 := by
    rw [stressletColVec_eq_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_norm, norm_sub_rev]
    have hci : |(y - x).ofLp i| ≤ ‖x - y‖ := by
      rw [← norm_sub_rev]; exact PiLp.norm_apply_le (y - x) i
    have hcj : |(y - x).ofLp j| ≤ ‖x - y‖ := by
      rw [← norm_sub_rev]; exact PiLp.norm_apply_le (y - x) j
    have hne : ‖x - y‖ ≠ 0 := (lt_of_lt_of_le hε hge).ne'
    calc 6 * |(y - x).ofLp i| * |(y - x).ofLp j| / ‖x - y‖ ^ 5 * ‖x - y‖
        ≤ 6 * ‖x - y‖ * ‖x - y‖ / ‖x - y‖ ^ 5 * ‖x - y‖ := by gcongr
      _ = 6 / ‖x - y‖ ^ 2 := by field_simp
      _ ≤ 6 / ε ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hε)
          ((sq_le_sq₀ hε.le (norm_nonneg _)).mpr hge)
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε⁻¹),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |deriv radialBumpUnit (ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)| * ε⁻¹ ^ 2 * 2 *
        |⟪x - y, stressletColVec y i j x⟫_ℝ|
      ≤ B₀ * ε⁻¹ ^ 2 * 2 * (‖x - y‖ * (6 / ε ^ 2)) := by
        gcongr
        · exact (hB _).trans (le_max_left _ _)
        · exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hstress_le (norm_nonneg _))
    _ ≤ B₀ * ε⁻¹ ^ 2 * 2 * ((2 * ε) * (6 / ε ^ 2)) := by gcongr
    _ = 24 * B₀ / ε ^ 3 := by have hne := hε.ne'; field_simp; ring

private lemma integral_ball_pointwiseDiv_radialShellCutoff_smul_stresslet
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in ball y (3 * ε),
        pointwiseDiv (fun z ↦ radialShellCutoff y ε z • stressletColVec y i j z) x =
      if i = j then 8 * Real.pi else 0 := by
  have h3ε : 0 < 3 * ε := by positivity
  have hΩ_ball := isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 3) le_rfl le_rfl
    zero_le_one h3ε y
  have hgg := hΩ_ball.integral_pointwiseDiv_eq_boundary_integral_of_open isOpen_univ (subset_univ _)
    ((contDiff_radialShellCutoff_smul_stresslet y hε i j).of_le (by simp)).contDiffOn
  rw [hgg, ← integral_frontier_ball_stresslet y h3ε i j, euclideanSurfaceMeasure_def,
    show (3 : ℕ) - 1 = 2 by norm_num]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
  rw [frontier_ball y h3ε.ne'] at hx
  have hx_norm : ‖x - y‖ = 3 * ε := by rwa [mem_sphere, dist_eq_norm] at hx
  rw [domainOutwardUnitNormal_ball (by norm_num : 2 ≤ 3) h3ε y hx]
  simp [radialShellCutoff_eq_one_of_ge hε (by linarith : 2 * ε ≤ ‖x - y‖)]

/-- **Stresslet Gauss identity outside $\overline{\Omega}$.** For any bounded $C^{k,\gamma}$
domain $\Omega \subset \mathbb{R}^3$ ($k \ge 1$) and any $y \notin \overline{\Omega}$,
$$\int_{\partial\Omega} \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle \, d\sigma(x) = 0.$$ -/
theorem IsBoundedCkHolderDomain.integral_stresslet_eq_of_notMem_closure
    {k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ closure Ω) (i j : Fin 3) :
    ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ
        ∂(euclideanSurfaceMeasure Ω) = 0 := by
  have hsub : closure Ω ⊆ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hx hxy ↦ hy (hxy ▸ hx)
  rw [← hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open isOpen_compl_singleton hsub
    ((contDiffOn_stressletColVec y i j).of_le (by simp))]
  exact setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
    pointwiseDiv_stressletColVec_eq_zero y i j fun h ↦ hy (h ▸ subset_closure hx)

/-- **Stresslet Gauss identity at interior points $y \in \Omega$.** For any bounded
$C^{k,\gamma}$ domain $\Omega \subset \mathbb{R}^3$ ($k \ge 1$) and any $y \in \Omega$,
$$\int_{\partial\Omega} \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle \, d\sigma(x)
= 8\pi \delta_{ij}.$$ -/
theorem IsBoundedCkHolderDomain.integral_stresslet_eq_of_mem
    {k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Ω) (i j : Fin 3) :
    ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ
        ∂(euclideanSurfaceMeasure Ω) = if i = j then 8 * Real.pi else 0 := by
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp (hΩ.isOpen.mem_nhds hy)
  let ε : ℝ := r / 4
  have hε : 0 < ε := by positivity
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ radialShellCutoff y ε x • stressletColVec y i j x
  have hgg_Ω := hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open isOpen_univ (subset_univ _)
    ((contDiff_radialShellCutoff_smul_stresslet y hε i j).of_le (by simp)).contDiffOn
  have hbdy_eq : ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ
        ∂(euclideanSurfaceMeasure Ω) =
      ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
    rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    have hx_not_Ω : x ∉ Ω := by rw [hΩ.isOpen.frontier_eq] at hx; exact hx.2
    have hge : 2 * ε ≤ ‖x - y‖ := by
      by_contra! hlt
      exact hx_not_Ω (hball_sub (by rw [mem_ball, dist_eq_norm]; dsimp [ε] at hlt; linarith))
    simp [F, radialShellCutoff_eq_one_of_ge hε hge]
  have hB3_sub : ball y (3 * ε) ⊆ Ω := fun x hx ↦ hball_sub (by
    rw [mem_ball, dist_eq_norm] at hx ⊢; dsimp [ε] at hx; linarith)
  have hvol_eq : ∫ x in Ω, pointwiseDiv F x = ∫ x in ball y (3 * ε), pointwiseDiv F x := by
    rw [← integral_indicator hΩ.isOpen.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet]
    congr 1; ext x
    by_cases hxb : x ∈ ball y (3 * ε)
    · rw [indicator_of_mem (hB3_sub hxb), indicator_of_mem hxb]
    · have hgt : 2 * ε < ‖x - y‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at hxb; linarith
      rw [indicator_of_notMem hxb, indicator_apply_eq_zero]
      exact fun _ ↦ pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_gt hε hgt i j
  rw [hbdy_eq, ← hgg_Ω, hvol_eq]
  exact integral_ball_pointwiseDiv_radialShellCutoff_smul_stresslet y i j hε

end StressletInteriorAndExterior

/-! ### 4. Boundary Integrability, Solid-Angle Jump on $\partial\Omega$, and Subtraction Identity -/

section StressletBoundaryAndSubtraction

private lemma euclideanHausdorffMeasure_two_singleton (y : EuclideanSpace ℝ (Fin 3)) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) {y} = 0 :=
  (Measure.euclideanHausdorffMeasure_zero_or_top (by norm_num : 0 < 2) {y}).resolve_right
    (by simp [Measure.euclideanHausdorffMeasure_zero])

private def chartSplitIso3 (C : BoundaryGraphChart 3) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-C.center)).trans
    (C.rotation.toAffineIsometryEquiv.trans
      (euclideanSplitEquiv (by norm_num : 0 < 3)).toAffineIsometryEquiv)

private lemma chartSplitIso3_apply (C : BoundaryGraphChart 3) (x : EuclideanSpace ℝ (Fin 3)) :
    chartSplitIso3 C x =
      WithLp.toLp 2 (verticalCoord (C.toCoord x), tangentialCoord (C.toCoord x)) := by
  change euclideanSplitEquiv (by norm_num : 0 < 3) (C.rotation ((-C.center) +ᵥ x)) = _
  rw [vadd_eq_add, add_comm, ← sub_eq_add_neg, ← BoundaryGraphChart.toCoord_apply,
    euclideanSplitEquiv_def]

private lemma chartSplitIso3_symm_apply (C : BoundaryGraphChart 3)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (chartSplitIso3 C).symm w = C.fromCoord (@euclideanSplitJoin 3 w.snd w.fst) := by
  apply (chartSplitIso3 C).injective
  rw [AffineIsometryEquiv.apply_symm_apply, chartSplitIso3_apply, C.toCoord_fromCoord,
    verticalCoord_euclideanSplitJoin (by norm_num), tangentialCoord_euclideanSplitJoin]
  rfl

private lemma volume_chartSplitIso3_prod (C : BoundaryGraphChart 3)
    (A : Set ℝ) (B : Set (EuclideanSpace ℝ (Fin 2))) :
    volume ((chartSplitIso3 C).symm ''
        ((WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin 2) → _) '' (A ×ˢ B))) =
      volume A * volume B := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    C.rotation.trans (euclideanSplitEquiv (by norm_num : 0 < 3))
  have hsymm_eq : ((chartSplitIso3 C).symm :
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 3)) =
      (fun x ↦ C.center + x) ∘ L.symm := by
    funext w; apply (chartSplitIso3 C).injective
    rw [AffineIsometryEquiv.apply_symm_apply]; symm
    change euclideanSplitEquiv (by norm_num : 0 < 3)
      (C.rotation ((-C.center) +ᵥ (C.center + L.symm w))) = w
    rw [vadd_eq_add, neg_add_cancel_left]; exact L.apply_symm_apply w
  have hmp2 : MeasurePreserving
      (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
      (volume.prod volume) volume := WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))
  have hmp_symm : MeasurePreserving (chartSplitIso3 C).symm volume volume := by
    rw [hsymm_eq]; exact (measurePreserving_add_left volume C.center).comp L.symm.measurePreserving
  rw [← hmp_symm.measure_preimage_emb (chartSplitIso3 C).symm.toHomeomorph.measurableEmbedding,
    Set.preimage_image_eq _ (chartSplitIso3 C).symm.injective,
    ← hmp2.measure_preimage_emb
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin 2))).symm.toHomeomorph.measurableEmbedding,
    Set.preimage_image_eq _ (fun a b h ↦ congrArg WithLp.ofLp h), Measure.prod_prod]

private lemma normalGraphEmbedding_eq3 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.normalGraphEmbedding φ ξ = WithLp.toLp 2 (φ ξ, ξ) :=
  (WithLp.ext_iff 2).mpr (Prod.ext (TauCeti.normalGraphEmbedding_fst φ ξ)
    (TauCeti.normalGraphEmbedding_snd φ ξ))

private lemma abs_inner_stressletColVec_le_of_chord {C : ℝ} {y x : EuclideanSpace ℝ (Fin 3)}
    (hyx : x ≠ y) {ν : EuclideanSpace ℝ (Fin 3)}
    (hchord : |⟪y - x, ν⟫_ℝ| ≤ C * ‖x - y‖ ^ 2) (i j : Fin 3) :
    |⟪stressletColVec y i j x, ν⟫_ℝ| ≤ (6 * C) / ‖y - x‖ := by
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
  rw [stressletColVec_eq_smul, real_inner_smul_left, abs_mul, abs_div, abs_mul, abs_mul,
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_norm]
  have hci : |(y - x).ofLp i| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
  have hcj : |(y - x).ofLp j| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) j
  have hch : |⟪y - x, ν⟫_ℝ| ≤ C * ‖y - x‖ ^ 2 := by rwa [norm_sub_rev] at hchord
  calc (6 * |(y - x).ofLp i| * |(y - x).ofLp j| / ‖y - x‖ ^ 5) * |⟪y - x, ν⟫_ℝ|
      ≤ (6 * ‖y - x‖ * ‖y - x‖ / ‖y - x‖ ^ 5) * (C * ‖y - x‖ ^ 2) := by gcongr
    _ = (6 * C) / ‖y - x‖ := by have hne := hnorm_pos.ne'; field_simp

open TauCeti in
/-- **Surface integrability of the stresslet kernel on $\partial\Omega$.** On a bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$, for every boundary point $y \in \partial\Omega$,
$x \mapsto \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle$ is integrable with respect to
`euclideanSurfaceMeasure Ω`. -/
theorem IsBoundedCkHolderDomain.integrable_stresslet_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ frontier Ω) (i j : Fin 3) :
    Integrable (fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ)
      (euclideanSurfaceMeasure Ω) := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) := hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  obtain ⟨C_ch, hCch_nn, hCch⟩ := hΩ.exists_normal_chord_and_lipschitz_bound
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, _, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, _, hcd, hbd, _, hmatch⟩ := hcharts y hy
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ
  have hsing_zero := euclideanHausdorffMeasure_two_singleton y
  have hg_cont_on : ContinuousOn g (frontier Ω \ {y}) := fun x hx ↦
    (((contDiffOn_stressletColVec y i j).continuousOn.continuousWithinAt
      (mem_compl_singleton_iff.mpr hx.2)).mono fun _ (hz : _ ∈ frontier Ω \ {y}) ↦ hz.2).inner
      ((hΩ.continuousOn_domainOutwardUnitNormal x hx.1).mono
        fun _ (hz : _ ∈ frontier Ω \ {y}) ↦ hz.1)
  have hg_meas : AEStronglyMeasurable g (euclideanSurfaceMeasure Ω) := by
    rw [euclideanSurfaceMeasure_def]
    have hrest : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω) =
        μHE[2].restrict (frontier Ω \ {y}) := Measure.restrict_congr_set <| ae_eq_set.mpr
      ⟨measure_mono_null (fun _ hz ↦ by by_contra h; exact hz.2 ⟨hz.1, h⟩) hsing_zero,
        measure_mono_null (by simp) hsing_zero⟩
    rw [hrest]
    exact hg_cont_on.aestronglyMeasurable
      (isClosed_frontier.measurableSet.diff isClosed_singleton.measurableSet)
  have h_far : IntegrableOn g (ball y r₀)ᶜ (euclideanSurfaceMeasure Ω) := by
    refine Integrable.mono' (integrable_const ((6 * C_ch) / r₀)) hg_meas.restrict ?_
    rw [euclideanSurfaceMeasure_def,
      Measure.restrict_restrict isOpen_ball.isClosed_compl.measurableSet,
      ae_restrict_iff' (isOpen_ball.isClosed_compl.inter isClosed_frontier).measurableSet]
    refine Eventually.of_forall fun x ⟨hx_out, hx_fr⟩ ↦ ?_
    have hx_ge : r₀ ≤ ‖x - y‖ := by
      rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hx_out; exact hx_out
    have hxy : x ≠ y := by intro h; rw [h, sub_self, norm_zero] at hx_ge; linarith
    rw [Real.norm_eq_abs]
    refine (abs_inner_stressletColVec_le_of_chord hxy (hCch y hy x hx_fr).1 i j).trans ?_
    rw [norm_sub_rev]; exact div_le_div_of_nonneg_left (by positivity) hr₀ hx_ge
  have h_near : IntegrableOn g (ball y r₀) (euclideanSurfaceMeasure Ω) := by
    let e := chartSplitIso3 C
    let S₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ | |C.profile ξ| < (2 * M + 2) * r₀}
    let S_sub : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ ∈ S₀ | e.symm (normalGraphEmbedding C.profile ξ) ∈ ball y r₀}
    have hcd2 : ContDiff ℝ (2 : ℕ) C.profile := hcd
    have hlip : LipschitzWith ⟨M, hM.le⟩ C.profile :=
      lipschitzWith_of_nnNorm_fderiv_le (hcd2.differentiable (by norm_num)) fun ξ ↦ by
        rw [← norm_toNNReal, ← norm_iteratedFDeriv_one]
        exact Real.toNNReal_le_iff_le_coe.mpr (hbd 1 (by norm_num) ξ)
    have hS_meas : MeasurableSet S_sub :=
      (isOpen_ball.measurableSet.inter
        ((isOpen_lt (continuous_abs.comp hcd2.continuous) continuous_const).measurableSet)).inter
        (isOpen_ball.preimage
          (e.symm.continuous.comp (hlip.normalGraphEmbedding).continuous)).measurableSet
    have hto_fn : ∀ ξ, C.toCoord (e.symm (normalGraphEmbedding C.profile ξ)) =
        @euclideanSplitJoin 3 ξ (C.profile ξ) := fun ξ ↦ by
      rw [chartSplitIso3_symm_apply, C.toCoord_fromCoord, normalGraphEmbedding_eq3]; rfl
    have hset_eq : frontier Ω ∩ ball y r₀ =
        e.symm '' (normalGraphEmbedding C.profile '' S_sub) := by
      rw [inter_comm, ← hcent, C.inter_ball_frontier_eq hmatch hr₀ hM.le]
      ext x; constructor
      · intro hx
        rcases mem_ofPred_eq.mp hx with ⟨hxbC, hv⟩
        have hxb : x ∈ ball y r₀ := hcent ▸ hxbC
        have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxbC
        refine ⟨e x, ⟨tangentialCoord (C.toCoord x), ⟨?_, ?_⟩, ?_⟩, e.symm_apply_apply x⟩
        · rw [mem_ofPred_eq, mem_ball_zero_iff, ← hv]; exact mem_boundaryCylinder.mp hcyl
        · dsimp only [e]
          rw [normalGraphEmbedding_eq3, ← hv, ← chartSplitIso3_apply,
            (chartSplitIso3 C).symm_apply_apply]
          exact hxb
        · rw [chartSplitIso3_apply, hv, normalGraphEmbedding_eq3]
      · rintro ⟨w, ⟨ξ, hξ, rfl⟩, rfl⟩
        rcases mem_ofPred_eq.mp hξ with ⟨_, hxb⟩
        rw [← hcent] at hxb; rw [mem_ofPred_eq]
        exact ⟨hxb, by rw [hto_fn, verticalCoord_euclideanSplitJoin (by norm_num),
          tangentialCoord_euclideanSplitJoin]⟩
    rw [IntegrableOn, euclideanSurfaceMeasure_def,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_comm, hset_eq,
      show (3 : ℕ) - 1 = 2 by norm_num]
    change IntegrableOn g (e.symm '' (normalGraphEmbedding C.profile '' S_sub)) μHE[2]
    have hmp_surf : MeasurePreserving e.symm μHE[2] μHE[2] :=
      e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2
    rw [hmp_surf.integrableOn_image e.symm.toHomeomorph.measurableEmbedding]
    suffices IntegrableOn (g ∘ ⇑e.symm) (normalGraphEmbedding C.profile '' S_sub)
        μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] by
      convert this; exact finrank_euclideanSpace_fin.symm
    rw [integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
      hS_meas (fun ξ _ ↦ (hcd2.differentiable (by norm_num)) ξ)]
    have hdom_ball : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          (Real.sqrt (1 + M ^ 2) * (6 * C_ch)) * ‖ξ‖ ^ (-1 : ℝ))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) r₀) volume :=
      (integrableOn_norm_rpow_ball
        (by norm_num : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < -1)).const_mul _
    refine Integrable.mono' (hdom_ball.mono_set fun _ hξ ↦ (mem_ofPred_eq.mp hξ).1.1) ?_ ?_
    · have hrest0 : volume.restrict S_sub = volume.restrict (S_sub \ {0}) :=
        Measure.restrict_congr_set <| ae_eq_set.mpr
          ⟨measure_mono_null (fun _ hz ↦ by by_contra h; exact hz.2 ⟨hz.1, h⟩)
              (measure_singleton 0),
            measure_mono_null (by simp) (measure_singleton 0)⟩
      rw [hrest0]
      refine ContinuousOn.aestronglyMeasurable ?_
        (hS_meas.diff isClosed_singleton.measurableSet)
      have hmap_cont : Continuous
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ e.symm (normalGraphEmbedding C.profile ξ)) :=
        e.symm.continuous.comp (hlip.normalGraphEmbedding).continuous
      have hmaps : MapsTo
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ e.symm (normalGraphEmbedding C.profile ξ))
          (S_sub \ {0}) (frontier Ω \ {y}) := by
        rintro ξ ⟨hξS, hξ0⟩
        have hx_mem : e.symm (normalGraphEmbedding C.profile ξ) ∈ frontier Ω ∩ ball y r₀ := by
          rw [hset_eq]; exact ⟨_, ⟨ξ, hξS, rfl⟩, rfl⟩
        refine ⟨hx_mem.1, fun hxy ↦ hξ0 ?_⟩
        have hxy' : e.symm (normalGraphEmbedding C.profile ξ) = y := hxy
        have h0 : @euclideanSplitJoin 3 ξ (C.profile ξ) = 0 := by
          rw [← hto_fn, hxy', BoundaryGraphChart.toCoord_apply, hcent, sub_self, map_zero]
        have h1 := norm_tangentialCoord_le (@euclideanSplitJoin 3 ξ (C.profile ξ))
        rw [tangentialCoord_euclideanSplitJoin, h0, norm_zero] at h1
        exact norm_le_zero_iff.mp h1
      exact ((Real.continuous_sqrt.comp (continuous_const.add ((continuous_norm.pow 2).comp
        (hcd2.continuous_fderiv (by norm_num))))).continuousOn).smul
        (hg_cont_on.comp hmap_cont.continuousOn hmaps)
    · rw [ae_restrict_iff' hS_meas]
      have hne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2) ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ0 hξS
      set x := e.symm (normalGraphEmbedding C.profile ξ)
      have hx_mem : x ∈ frontier Ω ∩ ball y r₀ := by rw [hset_eq]; exact ⟨_, ⟨ξ, hξS, rfl⟩, rfl⟩
      have hnorm_ge : ‖ξ‖ ≤ ‖y - x‖ := by
        have h1 : ‖ξ‖ ≤ ‖C.toCoord x‖ := by
          rw [hto_fn]; simpa [tangentialCoord_euclideanSplitJoin] using
            norm_tangentialCoord_le (@euclideanSplitJoin 3 ξ (C.profile ξ))
        rwa [BoundaryGraphChart.toCoord_apply, hcent, C.rotation.norm_map, norm_sub_rev] at h1
      have hxy : x ≠ y := fun h ↦ hξ0 (norm_le_zero_iff.mp (by simpa [h] using hnorm_ge))
      have hfd_le : ‖fderiv ℝ C.profile ξ‖ ≤ M := by
        rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by norm_num) ξ
      have hsqrt_le : Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) ≤ Real.sqrt (1 + M ^ 2) :=
        Real.sqrt_le_sqrt (by gcongr)
      have hg_le : |g x| ≤ (6 * C_ch) * ‖ξ‖ ^ (-1 : ℝ) := by
        refine (abs_inner_stressletColVec_le_of_chord hxy (hCch y hy x hx_mem.1).1 i j).trans ?_
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.mpr hξ0) hnorm_ge
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      exact mul_le_mul hsqrt_le hg_le (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [← integrableOn_univ, ← union_compl_self (ball y r₀)]; exact h_near.union h_far

private lemma integral_halfSpace_pointwiseDiv_radialShellCutoff
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 3) | 0 < verticalCoord (Q (x - y))},
        pointwiseDiv (fun z ↦ radialShellCutoff y ε z • stressletColVec y i j z) x =
      if i = j then 4 * Real.pi else 0 := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ radialShellCutoff y ε x • stressletColVec y i j x
  let H_pos : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < verticalCoord (Q (x - y))}
  let H_neg : Set (EuclideanSpace ℝ (Fin 3)) := {x | verticalCoord (Q (x - y)) < 0}
  let H_zero : Set (EuclideanSpace ℝ (Fin 3)) := {x | verticalCoord (Q (x - y)) = 0}
  have hF_cd : ContDiff ℝ 1 F := contDiffOn_univ.mp
    (((contDiff_radialShellCutoff_smul_stresslet y hε i j).of_le (by simp)).contDiffOn)
  have hF_div_cont : Continuous (pointwiseDiv F) := by
    rw [← continuousOn_univ]; exact continuousOn_pointwiseDiv isOpen_univ hF_cd.contDiffOn
  have hH_pos_open : IsOpen H_pos := isOpen_lt continuous_const
    ((continuous_verticalCoord 3).comp (Q.continuous.comp (continuous_id.sub continuous_const)))
  have hH_neg_open : IsOpen H_neg := isOpen_lt
    ((continuous_verticalCoord 3).comp (Q.continuous.comp (continuous_id.sub continuous_const)))
    continuous_const
  have hHz_null : volume H_zero = 0 := by
    let C₀ : BoundaryGraphChart 3 := { center := y, rotation := Q, profile := fun _ ↦ 0 }
    have himg : (chartSplitIso3 C₀).symm '' ((WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin 2) → _) ''
        (({0} : Set ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))))) = H_zero := by
      ext x; constructor
      · rintro ⟨w, ⟨⟨s, ξ⟩, ⟨hs, _⟩, rfl⟩, rfl⟩
        rw [mem_singleton_iff] at hs; dsimp only [H_zero, mem_ofPred_eq]
        rw [← BoundaryGraphChart.toCoord_apply (C := C₀), chartSplitIso3_symm_apply,
          C₀.toCoord_fromCoord, verticalCoord_euclideanSplitJoin (by norm_num)]
        exact hs
      · intro hx
        have hx0 : verticalCoord (C₀.toCoord x) = 0 := by
          rw [BoundaryGraphChart.toCoord_apply]; exact hx
        refine ⟨chartSplitIso3 C₀ x,
          ⟨(verticalCoord (C₀.toCoord x), tangentialCoord (C₀.toCoord x)),
            ⟨mem_singleton_iff.mpr hx0, mem_univ _⟩, (chartSplitIso3_apply C₀ x).symm⟩,
          (chartSplitIso3 C₀).symm_apply_apply x⟩
    rw [← himg, volume_chartSplitIso3_prod, Real.volume_singleton, zero_mul]
  let τ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineIsometryEquiv.pointReflection ℝ y
  have hτ_apply : ∀ x, τ x = y - (x - y) := fun x ↦ by
    simp [τ, AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
  have hτ_inv : ∀ x, τ (τ x) = x := fun x ↦ by simp [hτ_apply]
  have hF_odd : ∀ x, F (τ x) = -F x := fun x ↦ by
    have hsub : τ x - y = -(x - y) := by rw [hτ_apply]; abel
    have hcut : radialShellCutoff y ε (τ x) = radialShellCutoff y ε x := by
      rw [radialShellCutoff, radialShellCutoff, hsub, norm_neg]
    have hvec : stressletColVec y i j (τ x) = -stressletColVec y i j x := by
      ext k; have hyτ : y - τ x = x - y := by rw [hτ_apply]; abel
      simp only [stressletColVec_ofLp_apply, PiLp.neg_apply, stressletTensor_def, hyτ, norm_sub_rev]
      have hneg : (x - y).ofLp = fun m ↦ -(y - x).ofLp m := funext fun m ↦ by
        rw [← neg_sub y x, PiLp.neg_apply]
      simp only [hneg]; ring
    simp [F, hcut, hvec]
  have hdiv_even : ∀ x, pointwiseDiv F (τ x) = pointwiseDiv F x := fun x ↦ by
    have hτ_fd : HasFDerivAt τ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
      rw [show (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
          fun z ↦ (y + y) - z from funext fun z ↦ by rw [hτ_apply]; abel]
      refine ((hasFDerivAt_const (y + y) x).sub (hasFDerivAt_id x)).congr_fderiv ?_; ext v; simp
    have hcomp1 := ((hF_cd.differentiable one_ne_zero) (τ x)).hasFDerivAt.comp (f := τ) x hτ_fd
    have hcomp2 : HasFDerivAt (fun z ↦ F (τ z)) (-fderiv ℝ F x) x := by
      rw [show (fun z ↦ F (τ z)) = fun z ↦ -F z from funext hF_odd]
      exact ((hF_cd.differentiable one_ne_zero) x).hasFDerivAt.neg
    have hfd_eq := hcomp1.unique hcomp2
    have hfd_τ : fderiv ℝ F (τ x) = fderiv ℝ F x := by
      ext v k; have h1 := DFunLike.congr_fun hfd_eq (-v)
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_id', id_eq,
        map_neg, neg_inj] at h1
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp k) h1
    rw [pointwiseDiv_apply, pointwiseDiv_apply, hfd_τ]
  have hv_neg : ∀ w : EuclideanSpace ℝ (Fin 3), verticalCoord (-w) = -verticalCoord w := fun w ↦ by
    rw [verticalCoord_apply_of_pos (by norm_num : 0 < 3),
      verticalCoord_apply_of_pos (by norm_num : 0 < 3), PiLp.neg_apply]
  have hτ_img : τ '' (ball y (3 * ε) ∩ H_pos) = ball y (3 * ε) ∩ H_neg := by
    ext z; constructor
    · rintro ⟨x, ⟨hxb, hxH⟩, rfl⟩; have hsub : τ x - y = -(x - y) := by rw [hτ_apply]; abel
      refine ⟨by rw [mem_ball, dist_eq_norm, hsub, norm_neg]; exact hxb, ?_⟩
      dsimp only [H_neg, mem_ofPred_eq]; have hp : 0 < verticalCoord (Q (x - y)) := hxH
      rw [hsub, map_neg, hv_neg]; linarith
    · rintro ⟨hzb, hzH⟩; have hsub : τ z - y = -(z - y) := by rw [hτ_apply]; abel
      refine ⟨τ z, ⟨by rw [mem_ball, dist_eq_norm, hsub, norm_neg]; exact hzb, ?_⟩, hτ_inv z⟩
      dsimp only [H_pos, mem_ofPred_eq]; have hn : verticalCoord (Q (z - y)) < 0 := hzH
      rw [hsub, map_neg, hv_neg]; linarith
  have hsymm_int : ∫ x in ball y (3 * ε) ∩ H_neg, pointwiseDiv F x =
      ∫ x in ball y (3 * ε) ∩ H_pos, pointwiseDiv F x := by
    have hmp_τ : MeasurePreserving τ μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))]
        μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))] :=
      τ.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure _
    rw [← euclideanHausdorffMeasure_eq_volume, ← hτ_img,
      hmp_τ.setIntegral_image_emb τ.toHomeomorph.measurableEmbedding]
    exact setIntegral_congr_fun (isOpen_ball.inter hH_pos_open).measurableSet fun x _ ↦ hdiv_even x
  have hball_split : ∫ x in ball y (3 * ε), pointwiseDiv F x =
      (∫ x in ball y (3 * ε) ∩ H_pos, pointwiseDiv F x) +
        (∫ x in ball y (3 * ε) ∩ H_neg, pointwiseDiv F x) := by
    have hae : ball y (3 * ε) =ᵐ[volume]
        (ball y (3 * ε) ∩ H_pos) ∪ (ball y (3 * ε) ∩ H_neg) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) hHz_null, measure_mono_null (by simp) hHz_null⟩
      rcases hx with ⟨hxb, hnot⟩; rw [mem_union, not_or] at hnot
      exact le_antisymm (not_lt.mp fun h ↦ hnot.1 ⟨hxb, h⟩) (not_lt.mp fun h ↦ hnot.2 ⟨hxb, h⟩)
    have hint_cb :=
      hF_div_cont.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall y (3 * ε))
    rw [setIntegral_congr_set hae, setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (α := ℝ) ((Set.mem_inter_iff _ _ _).mp h1).2 ((Set.mem_inter_iff _ _ _).mp h2).2)
      (isOpen_ball.inter hH_neg_open).measurableSet
      (hint_cb.mono_set (inter_subset_left.trans ball_subset_closedBall))
      (hint_cb.mono_set (inter_subset_left.trans ball_subset_closedBall))]
  have hH_eq_ballH : ∫ x in H_pos, pointwiseDiv F x =
      ∫ x in ball y (3 * ε) ∩ H_pos, pointwiseDiv F x := by
    rw [← integral_indicator hH_pos_open.measurableSet,
      ← integral_indicator (isOpen_ball.inter hH_pos_open).measurableSet]
    congr 1; ext x
    by_cases hx2 : ‖x - y‖ ≤ 2 * ε
    · have hxb : x ∈ ball y (3 * ε) := by rw [mem_ball, dist_eq_norm]; linarith
      by_cases hxH : x ∈ H_pos <;> simp [hxH, hxb]
    · have h0 := pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_gt hε (not_le.mp hx2) i j
      by_cases hxH : x ∈ H_pos
      · by_cases hxb : x ∈ ball y (3 * ε)
        · simp [hxH, hxb]
        · rw [indicator_of_mem hxH,
            indicator_of_notMem (fun h ↦ hxb ((Set.mem_inter_iff _ _ _).mp h).1), h0]
      · simp [hxH]
  have hball_val := integral_ball_pointwiseDiv_radialShellCutoff_smul_stresslet y i j hε
  change ∫ x in H_pos, pointwiseDiv F x = _
  rw [hH_eq_ballH]; rw [hball_split, hsymm_int] at hball_val
  split_ifs at hball_val ⊢ <;> linarith [show 8 * Real.pi = 2 * (4 * Real.pi) by ring]

private lemma exists_quadratic_profile_bound {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ0 : ψ 0 = 0) (hψ_fd0 : fderiv ℝ ψ 0 = 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ / 2),
      |ψ ξ| ≤ M₂ * ‖ξ‖ ^ 2 := by
  have hcd_fd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ / 2)).exists_bound_of_continuousOn
      ((hcd_fd.continuous_fderiv one_ne_zero).continuousOn)
  let M₂ : ℝ := max B 0; have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  refine ⟨M₂, hM₂_nn, fun ξ hξ ↦ ?_⟩
  have h0_cb : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 (r₀ / 2) :=
    mem_closedBall_self (half_pos hr₀).le
  have hfd_le : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ / 2),
      ‖fderiv ℝ ψ z‖ ≤ M₂ * ‖z‖ := fun z hz ↦ by
    have hm := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (r₀ / 2)).norm_image_sub_le_of_norm_fderiv_le (C := M₂)
      (fun u _ ↦ (hcd_fd.differentiable one_ne_zero) u)
      (fun u hu ↦ (hB u hu).trans (le_max_left B 0)) h0_cb hz
    simpa [hψ_fd0] using hm
  have hm_ψ :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖ξ‖).norm_image_sub_le_of_norm_fderiv_le
      (C := M₂ * ‖ξ‖) (fun u _ ↦ ((hψ.of_le (by norm_num)).differentiable one_ne_zero) u)
      (fun z hz ↦ (hfd_le z (closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hξ) hz)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hM₂_nn))
      (mem_closedBall_self (norm_nonneg ξ)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa [hψ0, Real.norm_eq_abs, sq, mul_assoc] using hm_ψ

/-- **Three-dimensional stresslet Gauss identity on bounded $C^{2,0}$ domains.** For every bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$ and every evaluation point $y \in \mathbb{R}^3$,
$$\int_{\partial\Omega} \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle \, d\sigma(x)
= c_\Omega(y)\,\delta_{ij},$$
where $c_\Omega(y) = 8\pi$ for $y \in \Omega$, $c_\Omega(y) = 4\pi$ for $y \in \partial\Omega$, and
$c_\Omega(y) = 0$ for $y \notin \overline{\Omega}$. -/
theorem IsBoundedCkHolderDomain.integral_stresslet_eq_solidAngleWeight
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ
        ∂(euclideanSurfaceMeasure Ω) =
      stokesSolidAngleWeight Ω y * (if i = j then 1 else 0) := by
  by_cases hyΩ : y ∈ Ω
  · rw [stokesSolidAngleWeight_of_mem hyΩ, hΩ.integral_stresslet_eq_of_mem hyΩ i j]
    split_ifs <;> ring
  by_cases hycl : y ∈ closure Ω
  · have hy : y ∈ frontier Ω := ⟨hycl, by rwa [hΩ.isOpen.interior_eq]⟩
    rw [stokesSolidAngleWeight_of_mem_frontier hΩ.isOpen hy]
    obtain ⟨Q, r₀, M, ψ, hr₀, hM, hψ_cd, hψ0, hψ_fd0, _, _, _, hmatch⟩ :=
      hΩ.exists_tangent_aligned_chart hy
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_quadratic_profile_bound hψ_cd hψ0 hψ_fd0 hr₀
    obtain ⟨C_div, _, hCdiv⟩ := norm_pointwiseDiv_radialShellCutoff_smul_stresslet_le
    let r₁ : ℝ := min (r₀ / 8) ((2 * M + 2) * r₀ / 8)
    have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
    let ε : ℕ → ℝ := fun m ↦ r₁ / ((m : ℝ) + 1)
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ div_pos hr₁ (by positivity)
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      simpa [ε, div_eq_mul_inv] using
        (tendsto_const_nhds (x := r₁)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h2ε_small : ∀ m, 2 * ε m < r₀ / 2 ∧ 2 * ε m < (2 * M + 2) * r₀ := fun m ↦ by
      have hle : ε m ≤ r₁ := div_le_self hr₁.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact ⟨by linarith [min_le_left (r₀ / 8) ((2 * M + 2) * r₀ / 8)],
        by linarith [min_le_right (r₀ / 8) ((2 * M + 2) * r₀ / 8)]⟩
    let F : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun m x ↦ radialShellCutoff y (ε m) x • stressletColVec y i j x
    let L_int : ℝ :=
      ∫ x, ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)
    have htend_bdy : Tendsto (fun m ↦ ∫ x in Ω, pointwiseDiv (F m) x) atTop (𝓝 L_int) := by
      have hgg_m : ∀ m, ∫ x in Ω, pointwiseDiv (F m) x =
          ∫ x, ⟪F m x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := fun m ↦
        hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open isOpen_univ (subset_univ _)
          ((contDiff_radialShellCutoff_smul_stresslet y (hε_pos m) i j).of_le (by simp)).contDiffOn
      simp_rw [hgg_m]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ‖)
        (fun m ↦ ((contDiff_radialShellCutoff y (ε m)).continuous.aestronglyMeasurable.mul
          (hΩ.integrable_stresslet_frontier hy i j).aestronglyMeasurable).congr
          (Eventually.of_forall fun x ↦ by simp [F, real_inner_smul_left]))
        (hΩ.integrable_stresslet_frontier hy i j).norm (fun m ↦ Eventually.of_forall fun x ↦ by
          simp only [F, real_inner_smul_left, Real.norm_eq_abs, abs_mul]
          rw [abs_of_nonneg (radialShellCutoff_nonneg y (ε m) x)]
          exact mul_le_of_le_one_left (abs_nonneg _) (radialShellCutoff_le_one y (ε m) x)) ?_
      rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂μHE[2], x ≠ y := by
        rw [ae_iff]; simpa using euclideanHausdorffMeasure_two_singleton y
      filter_upwards [hne] with x hxy _
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hev : ∀ᶠ m in atTop, 2 * ε m ≤ ‖x - y‖ :=
        (hε_tend.const_mul 2).eventually_le_const (by linarith)
      have hlim_cut : Tendsto (fun m ↦ radialShellCutoff y (ε m) x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr'
          (hev.mono fun m hm ↦ (radialShellCutoff_eq_one_of_ge (hε_pos m) hm).symm)
      simpa [F, real_inner_smul_left] using
        hlim_cut.mul_const ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ
    let H_pos : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < verticalCoord (Q (x - y))}
    have hH_pos_open : IsOpen H_pos := isOpen_lt continuous_const
      ((continuous_verticalCoord 3).comp (Q.continuous.comp (continuous_id.sub continuous_const)))
    have htend_vol : Tendsto (fun m ↦ ∫ x in Ω, pointwiseDiv (F m) x) atTop
        (𝓝 (if i = j then 4 * Real.pi else 0)) := by
      rw [Metric.tendsto_nhds]; intro δ hδ
      let C_err : ℝ := 128 * C_div * M₂ + 1
      have hCerr_pos : 0 < C_err := by positivity
      filter_upwards [hε_tend.eventually (gt_mem_nhds (div_pos hδ hCerr_pos))] with m hm
      have hhalf := integral_halfSpace_pointwiseDiv_radialShellCutoff Q y i j (hε_pos m)
      rw [Real.dist_eq]
      change |(∫ x in Ω, pointwiseDiv (F m) x) - (if i = j then 4 * Real.pi else 0)| < δ
      rw [← hhalf]
      rcases h2ε_small m with ⟨h2ε_r0, h2ε_vert⟩
      let C_ch : BoundaryGraphChart 3 := { center := y, rotation := Q, profile := ψ }
      let e := chartSplitIso3 C_ch
      let W_box : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
        Icc (-4 * M₂ * (ε m) ^ 2) (4 * M₂ * (ε m) ^ 2) ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε m)
      let S_diff := e.symm '' ((WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin 2) → _) '' W_box)
      have hvol_box : volume S_diff ≤ ENNReal.ofReal (128 * M₂ * (ε m) ^ 4) := by
        rw [volume_chartSplitIso3_prod, Real.volume_Icc]
        have hbox2 : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε m) ⊆
            (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
              Set.pi univ fun _ : Fin 2 ↦ Icc (-(2 * ε m)) (2 * ε m) := fun ξ hξ ↦ by
          rw [mem_closedBall_zero_iff] at hξ
          exact ⟨ξ.ofLp, fun a _ ↦ mem_Icc.mpr (abs_le.mp ((PiLp.norm_apply_le ξ a).trans hξ)),
            rfl⟩
        have hball2 : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * ε m)) ≤
            ENNReal.ofReal ((4 * ε m) ^ 2) := by
          refine (measure_mono hbox2).trans ?_
          rw [← (PiLp.volume_preserving_toLp (ι := Fin 2)).measure_preimage_emb
              (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding,
            Function.Injective.preimage_image (fun a b h ↦ congrArg WithLp.ofLp h),
            volume_pi_pi]
          simp only [Real.volume_Icc, Fin.prod_univ_two,
            show 2 * ε m - -(2 * ε m) = 4 * ε m by ring,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * ε m), ← sq]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (ε m)])
        rw [show 4 * M₂ * (ε m) ^ 2 - -4 * M₂ * (ε m) ^ 2 = 8 * M₂ * (ε m) ^ 2 by ring]
        refine (mul_le_mul_of_nonneg_left hball2 (by positivity)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hzero_compl : ∀ x ∉ S_diff,
          Ω.indicator (pointwiseDiv (F m)) x - H_pos.indicator (pointwiseDiv (F m)) x = 0 := by
        intro x hx
        by_cases hx2 : ‖x - y‖ ≤ 2 * ε m
        · have hto_norm : ‖C_ch.toCoord x‖ = ‖x - y‖ := by
            rw [BoundaryGraphChart.toCoord_apply, Q.norm_map]
          set ξ := tangentialCoord (C_ch.toCoord x); set s := verticalCoord (C_ch.toCoord x)
          have hξ_le : ‖ξ‖ ≤ 2 * ε m :=
            (norm_tangentialCoord_le _).trans (by rw [hto_norm]; exact hx2)
          have hs_le : |s| ≤ 2 * ε m := by
            dsimp only [s]; rw [verticalCoord_apply_of_pos (by norm_num : 0 < 3)]
            exact (PiLp.norm_apply_le (C_ch.toCoord x) ⟨3 - 1, by norm_num⟩).trans
              (by rw [hto_norm]; exact hx2)
          have hcyl : C_ch.toCoord x ∈ boundaryCylinder 3 r₀ M := by
            rw [mem_boundaryCylinder]
            exact ⟨lt_of_le_of_lt hξ_le (by linarith), lt_of_le_of_lt hs_le h2ε_vert⟩
          have hΩ_iff : x ∈ Ω ↔ ψ ξ < s := by
            rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm1, _⟩
            refine ⟨fun hxΩ ↦ ?_, fun hlt ↦ ?_⟩
            · have hmem : C_ch.toCoord x ∈ C_ch.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M :=
                ⟨⟨x, hxΩ, rfl⟩, hcyl⟩
              rw [hm1, mem_ofPred_eq] at hmem; exact hmem.2
            · have hmem : C_ch.toCoord x ∈
                  {w | w ∈ boundaryCylinder 3 r₀ M ∧ ψ (tangentialCoord w) < verticalCoord w} :=
                ⟨hcyl, hlt⟩
              rw [← hm1, mem_inter_iff, C_ch.mem_image_toCoord, C_ch.fromCoord_toCoord] at hmem
              exact hmem.1
          have hψ_bound : |ψ ξ| ≤ 4 * M₂ * (ε m) ^ 2 := by
            calc |ψ ξ| ≤ M₂ * ‖ξ‖ ^ 2 :=
                  hM₂ ξ (mem_closedBall_zero_iff.mpr (hξ_le.trans h2ε_r0.le))
              _ ≤ M₂ * (2 * ε m) ^ 2 := mul_le_mul_of_nonneg_left
                  ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hξ_le) hM₂_nn
              _ = 4 * M₂ * (ε m) ^ 2 := by ring
          have hs_gt : 4 * M₂ * (ε m) ^ 2 < |s| := by
            by_contra! hs_le_b; apply hx
            refine ⟨WithLp.toLp 2 (s, ξ),
              ⟨(s, ξ), ⟨mem_Icc.mpr ⟨by linarith [(abs_le.mp hs_le_b).1],
                by linarith [(abs_le.mp hs_le_b).2]⟩, mem_closedBall_zero_iff.mpr hξ_le⟩, rfl⟩, ?_⟩
            rw [chartSplitIso3_symm_apply]; dsimp [s, ξ]
            rw [euclideanSplitJoin_tangentialCoord_verticalCoord, C_ch.fromCoord_toCoord]
          have hsame : x ∈ Ω ↔ x ∈ H_pos := by
            dsimp only [H_pos, mem_ofPred_eq]
            rw [hΩ_iff, ← BoundaryGraphChart.toCoord_apply (C := C_ch)]
            change ψ ξ < s ↔ 0 < s
            rcases lt_or_ge s 0 with hs_neg | hs_nn
            · rw [abs_of_neg hs_neg] at hs_gt
              exact iff_of_false (not_lt.mpr (by linarith [neg_abs_le (ψ ξ)]))
                (not_lt.mpr hs_neg.le)
            · rw [abs_of_nonneg hs_nn] at hs_gt
              exact iff_of_true (by linarith [le_abs_self (ψ ξ)])
                (lt_of_le_of_lt (by positivity) hs_gt)
          by_cases hxΩ : x ∈ Ω
          · rw [indicator_of_mem hxΩ, indicator_of_mem (hsame.mp hxΩ), sub_self]
          · rw [indicator_of_notMem hxΩ, indicator_of_notMem (fun h ↦ hxΩ (hsame.mpr h)), sub_self]
        · have h0 : pointwiseDiv (F m) x = 0 :=
            pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_gt
              (hε_pos m) (not_le.mp hx2) i j
          by_cases hxΩ : x ∈ Ω <;> by_cases hxH : x ∈ H_pos <;>
            simp only [indicator_of_mem, indicator_of_notMem, hxΩ, hxH, not_false_eq_true,
              h0, sub_self]
      have hF_div_m : Continuous (pointwiseDiv (F m)) := by
        rw [← continuousOn_univ]; exact continuousOn_pointwiseDiv isOpen_univ
          ((contDiff_radialShellCutoff_smul_stresslet y (hε_pos m) i j).of_le (by simp)).contDiffOn
      have hint_tot := hF_div_m.integrable_of_hasCompactSupport (μ := volume)
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2 * ε m))
          fun x hx ↦ by
            rw [Function.mem_support] at hx; rw [mem_closedBall, dist_eq_norm]; by_contra! hgt
            exact hx (pointwiseDiv_radialShellCutoff_smul_stresslet_eq_zero_of_gt
              (hε_pos m) hgt i j))
      have hfin_S : IsFiniteMeasure (volume.restrict S_diff) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt hvol_box ENNReal.ofReal_lt_top⟩
      have hdiff_le : |(∫ x in Ω, pointwiseDiv (F m) x) -
          (∫ x in H_pos, pointwiseDiv (F m) x)| ≤ C_err * ε m := by
        rw [← integral_indicator hΩ.isOpen.measurableSet,
          ← integral_indicator hH_pos_open.measurableSet, ← integral_sub
            ((integrable_indicator_iff hΩ.isOpen.measurableSet).mpr hint_tot.integrableOn)
            ((integrable_indicator_iff hH_pos_open.measurableSet).mpr hint_tot.integrableOn),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x in S_diff, ‖Ω.indicator (pointwiseDiv (F m)) x -
              H_pos.indicator (pointwiseDiv (F m)) x‖
            ≤ ∫ _ in S_diff, (C_div / (ε m) ^ 3) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
              dsimp only; rw [Real.norm_eq_abs]
              by_cases hxΩ : x ∈ Ω <;> by_cases hxH : x ∈ H_pos
              · simp only [indicator_of_mem, hxΩ, hxH, sub_self, abs_zero]; positivity
              · simp only [indicator_of_mem, indicator_of_notMem, hxΩ, hxH, not_false_eq_true,
                  sub_zero]; exact hCdiv y i j (hε_pos m) x
              · simp only [indicator_of_mem, indicator_of_notMem, hxΩ, hxH, not_false_eq_true,
                  zero_sub, abs_neg]; exact hCdiv y i j (hε_pos m) x
              · simp only [indicator_of_notMem, hxΩ, hxH, not_false_eq_true, sub_self, abs_zero]
                positivity
          _ = (C_div / (ε m) ^ 3) * volume.real S_diff := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ (C_div / (ε m) ^ 3) * (128 * M₂ * (ε m) ^ 4) := by
              gcongr; rw [Measure.real_def]
              exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hvol_box).trans_eq
                (ENNReal.toReal_ofReal (by positivity))
          _ = (128 * C_div * M₂) * ε m := by have hne := (hε_pos m).ne'; field_simp
          _ ≤ C_err * ε m := by gcongr; dsimp [C_err]; linarith
      calc |(∫ x in Ω, pointwiseDiv (F m) x) -
              ∫ x in H_pos, pointwiseDiv (F m) x| ≤ C_err * ε m := hdiff_le
        _ < C_err * (δ / C_err) := mul_lt_mul_of_pos_left hm hCerr_pos
        _ = δ := mul_div_cancel₀ δ hCerr_pos.ne'
    have heq := tendsto_nhds_unique htend_bdy htend_vol
    dsimp only [L_int] at heq; rw [heq]; split_ifs <;> ring
  · rw [stokesSolidAngleWeight_of_notMem_closure hycl,
      hΩ.integral_stresslet_eq_of_notMem_closure hycl i j, zero_mul]

private lemma integrable_stresslet_mul_of_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContinuousOn f (frontier Ω))
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Integrable (fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * f x)
      (euclideanSurfaceMeasure Ω) := by
  have := hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  by_cases hy : y ∈ frontier Ω
  · have h_int := hΩ.integrable_stresslet_frontier hy i j
    refine Integrable.mono' (h_int.norm.const_mul (max B 0)) (h_int.aestronglyMeasurable.mul
      (by rw [euclideanSurfaceMeasure_def]
          exact hf.aestronglyMeasurable isClosed_frontier.measurableSet)) ?_
    rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left _ _)) (abs_nonneg _)
  · have hg_cont : ContinuousOn
        (fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * f x) (frontier Ω) :=
      (((contDiffOn_stressletColVec y i j).continuousOn.mono fun x hx hxy ↦ hy (hxy ▸ hx)).inner
        hΩ.continuousOn_domainOutwardUnitNormal).mul hf
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg_cont
    refine Integrable.mono' (integrable_const (max M 0)) (by
      rw [euclideanSurfaceMeasure_def]
      exact hg_cont.aestronglyMeasurable isClosed_frontier.measurableSet) ?_
    rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hx ↦ (hM x hx).trans (le_max_left _ _)

/-- **Exact stresslet subtraction identity on bounded $C^{2,0}$ domains.** For every bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$, every continuous boundary density
$\varphi \in C^0(\partial\Omega, \mathbb{R}^3)$, and every $y \in \mathbb{R}^3$,
$$\int_{\partial\Omega} \sum_{j=1}^3 \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle
(\varphi_j(x) - \varphi_j(y))\,d\sigma(x)
= \int_{\partial\Omega} \sum_{j=1}^3 \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle
\varphi_j(x)\,d\sigma(x) - c_\Omega(y)\,\varphi_i(y).$$ -/
theorem IsBoundedCkHolderDomain.integral_stresslet_sub_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContinuousOn φ (frontier Ω))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (∫ x, ∑ j : Fin 3,
      ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (φ x - φ y).ofLp j
      ∂(euclideanSurfaceMeasure Ω)) =
    (∫ x, ∑ j : Fin 3,
      ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (φ x).ofLp j
      ∂(euclideanSurfaceMeasure Ω)) -
      stokesSolidAngleWeight Ω y * (φ y).ofLp i := by
  let K (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ
  let μ := euclideanSurfaceMeasure Ω
  have hint_φ : ∀ j : Fin 3, Integrable (fun x ↦ K j x * (φ x).ofLp j) μ := fun j ↦
    integrable_stresslet_mul_of_continuousOn hΩ
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hφ) y i j
  have hint_c : ∀ j : Fin 3, Integrable (fun x ↦ K j x * (φ y).ofLp j) μ := fun j ↦
    integrable_stresslet_mul_of_continuousOn hΩ continuousOn_const y i j
  have hfn : ∀ j : Fin 3, (fun x ↦ K j x * (φ x - φ y).ofLp j) =
      fun x ↦ K j x * (φ x).ofLp j - K j x * (φ y).ofLp j :=
    fun j ↦ funext fun x ↦ by simp [PiLp.sub_apply, mul_sub]
  have hint_sub : ∀ j : Fin 3, Integrable (fun x ↦ K j x * (φ x - φ y).ofLp j) μ :=
    fun j ↦ (hfn j).symm ▸ ((hint_φ j).sub (hint_c j))
  have hterm : ∀ j : Fin 3, (∫ x, K j x * (φ x - φ y).ofLp j ∂μ) = (∫ x, K j x * (φ x).ofLp j ∂μ) -
      (stokesSolidAngleWeight Ω y * (if i = j then 1 else 0)) * (φ y).ofLp j := fun j ↦ by
    rw [hfn j, MeasureTheory.integral_sub (hint_φ j) (hint_c j),
      MeasureTheory.integral_mul_const, hΩ.integral_stresslet_eq_solidAngleWeight y i j]
  have hsum3 : ∀ {f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}, (∀ j, Integrable (f j) μ) →
      (∫ x, ∑ j : Fin 3, f j x ∂μ) = (∫ x, f 0 x ∂μ) + (∫ x, f 1 x ∂μ) + (∫ x, f 2 x ∂μ) := by
    intro f hf; simp only [Fin.sum_univ_three]
    exact (MeasureTheory.integral_add ((hf 0).add (hf 1)) (hf 2)).trans
      (congrArg (· + _) (MeasureTheory.integral_add (hf 0) (hf 1)))
  rw [hsum3 hint_sub, hsum3 hint_φ, hterm 0, hterm 1, hterm 2]
  fin_cases i <;> simp <;> ring

/-- **Boundary specialization of the stresslet subtraction identity.** For every bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$, every continuous boundary density
$\varphi \in C^0(\partial\Omega, \mathbb{R}^3)$, and every boundary point $y \in \partial\Omega$,
$$\int_{\partial\Omega} \sum_{j=1}^3 \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle
(\varphi_j(x) - \varphi_j(y))\,d\sigma(x)
= \int_{\partial\Omega} \sum_{j=1}^3 \langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle
\varphi_j(x)\,d\sigma(x) - 4\pi\,\varphi_i(y).$$ -/
theorem IsBoundedCkHolderDomain.integral_stresslet_sub_frontier_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContinuousOn φ (frontier Ω))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ frontier Ω) (i : Fin 3) :
    (∫ x, ∑ j : Fin 3,
      ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (φ x - φ y).ofLp j
      ∂(euclideanSurfaceMeasure Ω)) =
    (∫ x, ∑ j : Fin 3,
      ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (φ x).ofLp j
      ∂(euclideanSurfaceMeasure Ω)) -
      4 * Real.pi * (φ y).ofLp i := by
  rw [hΩ.integral_stresslet_sub_eq hφ y i, stokesSolidAngleWeight_of_mem_frontier hΩ.isOpen hy]

end StressletBoundaryAndSubtraction

end TauCeti.PDE

end
