/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesBoundaryIntegral.StressletGauss

import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Three-Dimensional Stokes Boundary Layer Potentials and Lorentz Reciprocal Flux

This module defines the three-dimensional hydrodynamic Stokes single-layer and double-layer
boundary integral potentials, the Newtonian Cauchy traction vector, and the Lorentz reciprocal flux
on bounded $C^{2,0}$ domains $\Omega \subset \mathbb{R}^3$, and establishes their linearity,
singularity-subtracted double-layer representation, boundary integrability on $\partial\Omega$, and
Stokeslet pairing identity:

1. **Single-layer and double-layer potentials**: defines
   `TauCeti.PDE.stokesSingleLayerPotential` and `TauCeti.PDE.stokesDoubleLayerPotential`, together
   with coordinate evaluation, zero/additivity/scalar-homogeneity/subtraction rules, and the
   singularity-subtracted representation
   `TauCeti.PDE.IsBoundedCkHolderDomain.stokesDoubleLayerPotential_eq_sub`.
2. **Cauchy traction and Lorentz reciprocal flux**: defines `TauCeti.PDE.newtonianCauchyTraction`
   and `TauCeti.PDE.lorentzReciprocalFlux` with coordinate evaluation and algebraic symmetries.
3. **Boundary integrability and Stokeslet pairing**: establishes pointwise kernel decay bounds,
   $\sigma_\Omega$-integrability of single-layer and double-layer kernels for continuous densities
   on $\partial\Omega$, and the fundamental normal-flux pairing
   `TauCeti.PDE.integrable_and_integral_lorentz_stokeslet_frontier`.

## Main declarations

* `TauCeti.PDE.stokesSingleLayerPotential`, `stokesSingleLayerPotential_def`,
  `stokesSingleLayerPotential_ofLp_apply`, `stokesSingleLayerPotential_zero`,
  `stokesSingleLayerPotential_add`, `stokesSingleLayerPotential_smul`,
  `stokesSingleLayerPotential_sub`.
* `TauCeti.PDE.stokesDoubleLayerPotential`, `stokesDoubleLayerPotential_def`,
  `stokesDoubleLayerPotential_ofLp_apply`, `stokesDoubleLayerPotential_zero`,
  `stokesDoubleLayerPotential_add`, `stokesDoubleLayerPotential_smul`,
  `stokesDoubleLayerPotential_sub`,
  `IsBoundedCkHolderDomain.stokesDoubleLayerPotential_eq_sub`,
  `IsBoundedCkHolderDomain.stokesDoubleLayerPotential_frontier_eq_sub`.
* `TauCeti.PDE.newtonianCauchyTraction`, `newtonianCauchyTraction_def`,
  `newtonianCauchyTraction_ofLp_apply`, `newtonianCauchyTraction_zero_normal`.
* `TauCeti.PDE.lorentzReciprocalFlux`, `lorentzReciprocalFlux_def`,
  `lorentzReciprocalFlux_ofLp_apply`, `lorentzReciprocalFlux_self`, `lorentzReciprocalFlux_swap`.
* `TauCeti.PDE.integrable_stokesSingleLayer_mul`, `TauCeti.PDE.integrable_stokesDoubleLayer_mul`,
  `TauCeti.PDE.integrable_and_integral_lorentz_stokeslet_frontier`.

## References

* J. Thomas Beale, Christina Jones, Jillian Reale, Svetlana Tlupova, *A Novel Regularization for
  Higher Accuracy in the Solution of 3D Stokes Flow*, arXiv:2108.13330 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Layer Potentials, Cauchy Traction, and Lorentz Flux -/

private lemma linearKernelPotential_add {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {K : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf₁ : ∀ i j, Integrable (fun x ↦ K i j x * (f₁ x).ofLp j) μ)
    (hf₂ : ∀ i j, Integrable (fun x ↦ K i j x * (f₂ x).ofLp j) μ) :
    (WithLp.toLp 2 fun i : Fin 3 ↦
      (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, K i j x * ((f₁ + f₂) x).ofLp j ∂μ) =
    (WithLp.toLp 2 fun i : Fin 3 ↦
      (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, K i j x * (f₁ x).ofLp j ∂μ) +
    (WithLp.toLp 2 fun i : Fin 3 ↦
      (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, K i j x * (f₂ x).ofLp j ∂μ) := by
  ext i
  have hsum : (fun x ↦ ∑ j : Fin 3, K i j x * ((f₁ + f₂) x).ofLp j) = fun x ↦
      (∑ j : Fin 3, K i j x * (f₁ x).ofLp j) + (∑ j : Fin 3, K i j x * (f₂ x).ofLp j) := by
    funext x; simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [PiLp.add_apply, hsum]
  rw [MeasureTheory.integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hf₁ i j)
    (integrable_finsetSum Finset.univ fun j _ ↦ hf₂ i j), mul_add]

private lemma linearKernelPotential_smul {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {K : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (WithLp.toLp 2 fun i : Fin 3 ↦
      (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, K i j x * ((c • f) x).ofLp j ∂μ) =
    c • (WithLp.toLp 2 fun i : Fin 3 ↦
      (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, K i j x * (f x).ofLp j ∂μ) := by
  ext i
  have hsum : (fun x ↦ ∑ j : Fin 3, K i j x * ((c • f) x).ofLp j) =
      fun x ↦ c * ∑ j : Fin 3, K i j x * (f x).ofLp j := by
    funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
  simp only [PiLp.smul_apply, smul_eq_mul, hsum, MeasureTheory.integral_const_mul]; ring

/-- Three-dimensional hydrodynamic Stokes single-layer potential
$\mathcal{S}_\Omega[f](y)_i = \frac{1}{8\pi} \int_{\partial\Omega} \sum_{j=0}^2 G_{ij}(y, x)
f_j(x)\,d\sigma(x)$. -/
def stokesSingleLayerPotential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, stokesletMatrix y x i j * (f x).ofLp j
      ∂(euclideanSurfaceMeasure Ω)

/-- Definitional unfolding of `stokesSingleLayerPotential`. -/
theorem stokesSingleLayerPotential_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesSingleLayerPotential Ω f y =
      WithLp.toLp 2 fun i : Fin 3 ↦
        (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, stokesletMatrix y x i j * (f x).ofLp j
          ∂(euclideanSurfaceMeasure Ω) := by rfl

/-- Coordinate evaluation of `stokesSingleLayerPotential`. -/
@[simp, grind =]
theorem stokesSingleLayerPotential_ofLp_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (stokesSingleLayerPotential Ω f y).ofLp i =
      (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3, stokesletMatrix y x i j * (f x).ofLp j
        ∂(euclideanSurfaceMeasure Ω) := by rfl

/-- The Stokes single-layer potential of the zero density vanishes identically. -/
@[simp, grind =]
theorem stokesSingleLayerPotential_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) : stokesSingleLayerPotential Ω 0 y = 0 := by ext i; simp

/-- Additivity of the Stokes single-layer potential for integrable densities. -/
theorem stokesSingleLayerPotential_add {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 3)}
    (hf₁ : ∀ i j, Integrable (fun x ↦ stokesletMatrix y x i j * (f₁ x).ofLp j)
      (euclideanSurfaceMeasure Ω))
    (hf₂ : ∀ i j, Integrable (fun x ↦ stokesletMatrix y x i j * (f₂ x).ofLp j)
      (euclideanSurfaceMeasure Ω)) :
    stokesSingleLayerPotential Ω (f₁ + f₂) y =
      stokesSingleLayerPotential Ω f₁ y + stokesSingleLayerPotential Ω f₂ y :=
  linearKernelPotential_add hf₁ hf₂

/-- Scalar homogeneity of the Stokes single-layer potential. -/
theorem stokesSingleLayerPotential_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesSingleLayerPotential Ω (c • f) y = c • stokesSingleLayerPotential Ω f y :=
  linearKernelPotential_smul c f

/-- Three-dimensional hydrodynamic Stokes double-layer potential
$\mathcal{D}_\Omega[q](y)_i = \frac{1}{8\pi} \int_{\partial\Omega} \sum_{j=0}^2
\langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle q_j(x)\,d\sigma(x)$. -/
def stokesDoubleLayerPotential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3,
      ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
        ∂(euclideanSurfaceMeasure Ω)

/-- Definitional unfolding of `stokesDoubleLayerPotential`. -/
theorem stokesDoubleLayerPotential_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerPotential Ω q y =
      WithLp.toLp 2 fun i : Fin 3 ↦
        (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3,
          ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
            ∂(euclideanSurfaceMeasure Ω) := by rfl

/-- Coordinate evaluation of `stokesDoubleLayerPotential`. -/
@[simp, grind =]
theorem stokesDoubleLayerPotential_ofLp_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (stokesDoubleLayerPotential Ω q y).ofLp i =
      (8 * Real.pi)⁻¹ * ∫ x, ∑ j : Fin 3,
        ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
          ∂(euclideanSurfaceMeasure Ω) := by rfl

/-- The Stokes double-layer potential of the zero density vanishes identically. -/
@[simp, grind =]
theorem stokesDoubleLayerPotential_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) : stokesDoubleLayerPotential Ω 0 y = 0 := by ext i; simp

/-- Additivity of the Stokes double-layer potential for integrable densities. -/
theorem stokesDoubleLayerPotential_add {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 3)}
    (hq₁ : ∀ i j, Integrable
      (fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q₁ x).ofLp j)
      (euclideanSurfaceMeasure Ω))
    (hq₂ : ∀ i j, Integrable
      (fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q₂ x).ofLp j)
      (euclideanSurfaceMeasure Ω)) :
    stokesDoubleLayerPotential Ω (q₁ + q₂) y =
      stokesDoubleLayerPotential Ω q₁ y + stokesDoubleLayerPotential Ω q₂ y :=
  linearKernelPotential_add hq₁ hq₂

/-- Scalar homogeneity of the Stokes double-layer potential. -/
theorem stokesDoubleLayerPotential_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerPotential Ω (c • q) y = c • stokesDoubleLayerPotential Ω q y :=
  linearKernelPotential_smul c q

/-- **Singularity-subtracted representation of the Stokes double-layer potential** on a bounded
$C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$. -/
theorem IsBoundedCkHolderDomain.stokesDoubleLayerPotential_eq_sub
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω)) (y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerPotential Ω q y =
      stokesDoubleLayerPotential Ω (fun x ↦ q x - q y) y +
        (stokesSolidAngleWeight Ω y / (8 * Real.pi)) • q y := by
  ext i
  simp only [stokesDoubleLayerPotential_ofLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hΩ.integral_stresslet_sub_eq hq y i]; ring

/-- Boundary specialization of `IsBoundedCkHolderDomain.stokesDoubleLayerPotential_eq_sub` for
$y \in \partial\Omega$, where $c_\Omega(y) / (8\pi) = 1/2$. -/
theorem IsBoundedCkHolderDomain.stokesDoubleLayerPotential_frontier_eq_sub
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω)) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ frontier Ω) :
    stokesDoubleLayerPotential Ω q y =
      stokesDoubleLayerPotential Ω (fun x ↦ q x - q y) y + (1 / 2 : ℝ) • q y := by
  rw [hΩ.stokesDoubleLayerPotential_eq_sub hq y,
    stokesSolidAngleWeight_of_mem_frontier hΩ.isOpen hy]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; congr 1; field_simp; norm_num

/-- Newtonian Cauchy traction vector $f_i(x) = \sum_{k=0}^2 \sigma_{ik}(u, p)(x)\,\nu_k(x)$. -/
def newtonianCauchyTraction (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ ∑ k : Fin 3, newtonianCauchyStress μ u p x i k * (ν x).ofLp k

/-- Definitional unfolding of `newtonianCauchyTraction`. -/
theorem newtonianCauchyTraction_def (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianCauchyTraction μ u p ν x =
      WithLp.toLp 2 fun i : Fin 3 ↦
        ∑ k : Fin 3, newtonianCauchyStress μ u p x i k * (ν x).ofLp k := by rfl

/-- Coordinate evaluation of `newtonianCauchyTraction`. -/
@[simp, grind =]
theorem newtonianCauchyTraction_ofLp_apply (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (newtonianCauchyTraction μ u p ν x).ofLp i =
      ∑ k : Fin 3, newtonianCauchyStress μ u p x i k * (ν x).ofLp k := by rfl

/-- Cauchy traction along a vanishing normal vector is zero. -/
@[simp, grind =]
theorem newtonianCauchyTraction_zero_normal (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianCauchyTraction μ u p 0 x = 0 := by ext i; simp

/-- Lorentz reciprocal flux vector field
$W_k(x) = \sum_{j=0}^2 (\sigma_{jk}(u, p)(x) v_j(x) - \sigma_{jk}(v, q)(x) u_j(x))$. -/
def lorentzReciprocalFlux (μ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    ∑ j : Fin 3, (newtonianCauchyStress μ u p x j k * (v x).ofLp j -
      newtonianCauchyStress μ v q x j k * (u x).ofLp j)

/-- Definitional unfolding of `lorentzReciprocalFlux`. -/
theorem lorentzReciprocalFlux_def (μ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p q : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorentzReciprocalFlux μ u v p q x =
      WithLp.toLp 2 fun k : Fin 3 ↦
        ∑ j : Fin 3, (newtonianCauchyStress μ u p x j k * (v x).ofLp j -
          newtonianCauchyStress μ v q x j k * (u x).ofLp j) := by rfl

/-- Coordinate evaluation of `lorentzReciprocalFlux`. -/
@[simp, grind =]
theorem lorentzReciprocalFlux_ofLp_apply (μ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p q : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (lorentzReciprocalFlux μ u v p q x).ofLp k =
      ∑ j : Fin 3, (newtonianCauchyStress μ u p x j k * (v x).ofLp j -
        newtonianCauchyStress μ v q x j k * (u x).ofLp j) := by rfl

/-- The Lorentz reciprocal flux of a flow with itself vanishes identically. -/
@[simp, grind =]
theorem lorentzReciprocalFlux_self (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorentzReciprocalFlux μ u u p p x = 0 := by ext k; simp

/-- Antisymmetry of `lorentzReciprocalFlux` under swapping $(u, p)$ and $(v, q)$. -/
theorem lorentzReciprocalFlux_swap (μ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p q : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorentzReciprocalFlux μ v u q p x = -lorentzReciprocalFlux μ u v p q x := by
  ext k; simp only [lorentzReciprocalFlux_ofLp_apply, PiLp.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 2. Kernel Decay, Boundary Integrability, and Stokeslet Pairing -/

/-- Coordinate expression of the fundamental Stokeslet velocity for a unit basis force $e_i$. -/
theorem stokesletVel_single_ofLp_apply {μ : ℝ} (hμ : μ ≠ 0)
    (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (stokesletVel 3 μ (EuclideanSpace.single i 1) (x - y)).ofLp j =
      (8 * Real.pi * μ)⁻¹ * stokesletMatrix y x i j := by
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have hc : 8 * Real.pi * μ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hμ
  have hs := sum_stokesletMatrix_mul hμ x y b j
  have hsum_b : ∑ m : Fin 3, stokesletMatrix x y j m * b.ofLp m = stokesletMatrix y x i j := by
    rw [Finset.sum_eq_single i]; · simp [b, stokesletMatrix_swap, stokesletMatrix_comm]
    · intro m _ hm; simp [b, hm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum_b] at hs
  calc (stokesletVel 3 μ b (x - y)).ofLp j
      = (8 * Real.pi * μ)⁻¹ * ((8 * Real.pi * μ) * (stokesletVel 3 μ b (x - y)).ofLp j) := by
          field_simp
    _ = (8 * Real.pi * μ)⁻¹ * stokesletMatrix y x i j := by rw [← hs]

/-- Newtonian Cauchy stress tensor of the fundamental Stokeslet solution with force $e_i$. -/
theorem newtonianCauchyStress_stokeslet_single {μ : ℝ} (hμ : μ ≠ 0)
    {y x : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) (i j k : Fin 3) :
    newtonianCauchyStress μ
        (fun z ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (z - y))
        (fun z ↦ stokesletPress 3 (EuclideanSpace.single i 1) (z - y)) x j k =
      -(8 * Real.pi)⁻¹ * stressletTensor y x i j k := by
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  rw [newtonianCauchyStress_symm, newtonianCauchyStress_stokeslet_eq_stressletTensor hμ b hxy k j]
  have hsum_b : ∑ m : Fin 3, stressletTensor x y k m j * b.ofLp m = -stressletTensor y x i j k := by
    rw [Finset.sum_eq_single i]
    · simp only [b, PiLp.single_apply, ite_true, mul_one]
      rw [stressletTensor_swap, stressletTensor_cycle]
    · intro m _ hm; simp [b, hm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum_b]; ring

/-- Normal Lorentz reciprocal flux pairing between $(u, p)$ and the shifted fundamental
Stokeslet solution with unit basis force $e_i$. -/
theorem inner_lorentzReciprocalFlux_stokeslet_eq {μ : ℝ} (hμ : μ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {y x : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) (i : Fin 3) :
    ⟪lorentzReciprocalFlux μ u
        (fun z ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (z - y))
        p (fun z ↦ stokesletPress 3 (EuclideanSpace.single i 1) (z - y)) x, ν x⟫_ℝ =
      (8 * Real.pi * μ)⁻¹ *
          ∑ j : Fin 3, stokesletMatrix y x i j * (newtonianCauchyTraction μ u p ν x).ofLp j +
        (8 * Real.pi)⁻¹ * ∑ j : Fin 3, ⟪stressletColVec y i j x, ν x⟫_ℝ * (u x).ofLp j := by
  rw [PiLp.inner_apply]
  have hinner_expand : ∑ k : Fin 3,
      ⟪(lorentzReciprocalFlux μ u
          (fun z ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (z - y))
          p (fun z ↦ stokesletPress 3 (EuclideanSpace.single i 1) (z - y)) x).ofLp k,
        (ν x).ofLp k⟫_ℝ =
      ∑ k : Fin 3, ∑ j : Fin 3,
        (newtonianCauchyStress μ u p x j k *
            (stokesletVel 3 μ (EuclideanSpace.single i 1) (x - y)).ofLp j * (ν x).ofLp k -
          newtonianCauchyStress μ
            (fun z ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (z - y))
            (fun z ↦ stokesletPress 3 (EuclideanSpace.single i 1) (z - y)) x j k *
            (u x).ofLp j * (ν x).ofLp k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial,
      lorentzReciprocalFlux_ofLp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner_expand, Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, stokesletVel_single_ofLp_apply hμ y x i,
    newtonianCauchyStress_stokeslet_single hμ hxy i, newtonianCauchyTraction_ofLp_apply]
  rw [sub_eq_add_neg]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, stressletColVec_ofLp_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise decay bound $|G_{ij}(y, x)| \le 2 / \|y - x\|$ for $x \ne y$. -/
theorem abs_stokesletMatrix_le {y x : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) (i j : Fin 3) :
    |stokesletMatrix y x i j| ≤ 2 / ‖y - x‖ := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hne : ‖y - x‖ ≠ 0 := hpos.ne'
  rw [stokesletMatrix_def]
  have h1 : |(if i = j then (1 : ℝ) else 0) / ‖y - x‖| ≤ 1 / ‖y - x‖ := by
    rw [abs_div, abs_norm]; split_ifs <;> simp [hpos.le]
  have h2 : |((y - x).ofLp i * (y - x).ofLp j) / ‖y - x‖ ^ 3| ≤ 1 / ‖y - x‖ := by
    rw [abs_div, abs_mul, abs_pow, abs_norm]
    have hci : |(y - x).ofLp i| ≤ ‖y - x‖ :=
      Real.norm_eq_abs ((y - x).ofLp i) ▸ PiLp.norm_apply_le (y - x) i
    have hcj : |(y - x).ofLp j| ≤ ‖y - x‖ :=
      Real.norm_eq_abs ((y - x).ofLp j) ▸ PiLp.norm_apply_le (y - x) j
    calc |(y - x).ofLp i| * |(y - x).ofLp j| / ‖y - x‖ ^ 3
        ≤ ‖y - x‖ * ‖y - x‖ / ‖y - x‖ ^ 3 := by gcongr
      _ = 1 / ‖y - x‖ := by field_simp
  calc |(if i = j then (1 : ℝ) else 0) / ‖y - x‖ +
        ((y - x).ofLp i * (y - x).ofLp j) / ‖y - x‖ ^ 3|
      ≤ |(if i = j then (1 : ℝ) else 0) / ‖y - x‖| +
        |((y - x).ofLp i * (y - x).ofLp j) / ‖y - x‖ ^ 3| := abs_add_le _ _
    _ ≤ 1 / ‖y - x‖ + 1 / ‖y - x‖ := add_le_add h1 h2
    _ = 2 / ‖y - x‖ := by ring

/-- Pointwise decay bound $|T_{ijk}(y, x)| \le 6 / \|y - x\|^2$ for $x \ne y$. -/
theorem abs_stressletTensor_le {y x : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y)
    (i j k : Fin 3) :
    |stressletTensor y x i j k| ≤ 6 / ‖y - x‖ ^ 2 := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hne : ‖y - x‖ ≠ 0 := hpos.ne'
  rw [stressletTensor_def, abs_div, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_norm]
  have hci : |(y - x).ofLp i| ≤ ‖y - x‖ :=
    Real.norm_eq_abs ((y - x).ofLp i) ▸ PiLp.norm_apply_le (y - x) i
  have hcj : |(y - x).ofLp j| ≤ ‖y - x‖ :=
    Real.norm_eq_abs ((y - x).ofLp j) ▸ PiLp.norm_apply_le (y - x) j
  have hck : |(y - x).ofLp k| ≤ ‖y - x‖ :=
    Real.norm_eq_abs ((y - x).ofLp k) ▸ PiLp.norm_apply_le (y - x) k
  calc 6 * |(y - x).ofLp i| * |(y - x).ofLp j| * |(y - x).ofLp k| / ‖y - x‖ ^ 5
      ≤ 6 * ‖y - x‖ * ‖y - x‖ * ‖y - x‖ / ‖y - x‖ ^ 5 := by gcongr
    _ = 6 / ‖y - x‖ ^ 2 := by field_simp

/-- Euclidean norm in $\mathbb{R}^3$ is bounded by the $\ell^1$ coordinate sum. -/
theorem norm_euclideanThree_le_sum_abs (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ≤ ∑ k : Fin 3, |(w).ofLp k| := by
  have hsq : ‖w‖ ^ 2 ≤ (∑ k : Fin 3, |(w).ofLp k|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun k _ ↦ abs_nonneg (w.ofLp k)
  nlinarith [norm_nonneg w, Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦
    abs_nonneg (w.ofLp k)]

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
    verticalCoord_euclideanSplitJoin (by norm_num), tangentialCoord_euclideanSplitJoin]; rfl

private lemma normalGraphEmbedding_eq3 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.normalGraphEmbedding φ ξ = WithLp.toLp 2 (φ ξ, ξ) :=
  (WithLp.ext_iff 2).mpr (Prod.ext (TauCeti.normalGraphEmbedding_fst φ ξ)
    (TauCeti.normalGraphEmbedding_snd φ ξ))

open TauCeti in
private lemma integrable_frontier_of_inv_norm_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (y : EuclideanSpace ℝ (Fin 3)) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_cont : ContinuousOn g (frontier Ω \ {y}))
    {C_b : ℝ} (hCb_nn : 0 ≤ C_b) (hCb : ∀ x ∈ frontier Ω \ {y}, |g x| ≤ C_b / ‖y - x‖) :
    Integrable g (euclideanSurfaceMeasure Ω) := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) := hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hy : y ∈ frontier Ω
  · rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, _, _, r₀, M, hck⟩
    rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
    obtain ⟨C, hcent, _, hcd, hbd, _, hmatch⟩ := hcharts y hy
    have hsing_zero := euclideanHausdorffMeasure_two_singleton y
    have hdiff_sub : frontier Ω \ (frontier Ω \ {y}) ⊆ {y} := fun _ hz ↦ by
      by_contra h; exact hz.2 ⟨hz.1, h⟩
    have hg_meas : AEStronglyMeasurable g (euclideanSurfaceMeasure Ω) := by
      rw [euclideanSurfaceMeasure_def, Measure.restrict_congr_set (ae_eq_set.mpr
        ⟨measure_mono_null hdiff_sub hsing_zero, measure_mono_null (by simp) hsing_zero⟩)]
      exact hg_cont.aestronglyMeasurable
        (isClosed_frontier.measurableSet.diff isClosed_singleton.measurableSet)
    have h_far : IntegrableOn g (ball y r₀)ᶜ (euclideanSurfaceMeasure Ω) := by
      refine Integrable.mono' (integrable_const (C_b / r₀)) hg_meas.restrict ?_
      rw [euclideanSurfaceMeasure_def,
        Measure.restrict_restrict isOpen_ball.isClosed_compl.measurableSet,
        ae_restrict_iff' (isOpen_ball.isClosed_compl.inter isClosed_frontier).measurableSet]
      refine Eventually.of_forall fun x ⟨hx_out, hx_fr⟩ ↦ ?_
      have hx_ge : r₀ ≤ ‖x - y‖ := by
        rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hx_out; exact hx_out
      have hxy : x ≠ y := by intro h; rw [h, sub_self, norm_zero] at hx_ge; linarith
      rw [Real.norm_eq_abs]; refine (hCb x ⟨hx_fr, hxy⟩).trans ?_
      rw [norm_sub_rev]; exact div_le_div_of_nonneg_left hCb_nn hr₀ hx_ge
    have h_near : IntegrableOn g (ball y r₀) (euclideanSurfaceMeasure Ω) := by
      let e := chartSplitIso3 C
      let S_sub : Set (EuclideanSpace ℝ (Fin 2)) :=
        {ξ ∈ {ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ | |C.profile ξ| < (2 * M + 2) * r₀} |
          e.symm (normalGraphEmbedding C.profile ξ) ∈ ball y r₀}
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
        · intro hx; rcases mem_ofPred_eq.mp hx with ⟨hxbC, hv⟩
          have hxb : x ∈ ball y r₀ := hcent ▸ hxbC
          have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxbC
          refine ⟨e x, ⟨tangentialCoord (C.toCoord x), ⟨?_, ?_⟩, ?_⟩, e.symm_apply_apply x⟩
          · rw [mem_ofPred_eq, mem_ball_zero_iff, ← hv]; exact mem_boundaryCylinder.mp hcyl
          · dsimp only [e]
            rw [normalGraphEmbedding_eq3, ← hv, ← chartSplitIso3_apply,
              (chartSplitIso3 C).symm_apply_apply]; exact hxb
          · rw [chartSplitIso3_apply, hv, normalGraphEmbedding_eq3]
        · rintro ⟨w, ⟨ξ, hξ, rfl⟩, rfl⟩
          rcases mem_ofPred_eq.mp hξ with ⟨_, hxb⟩; rw [← hcent] at hxb; rw [mem_ofPred_eq]
          exact ⟨hxb, by rw [hto_fn, verticalCoord_euclideanSplitJoin (by norm_num),
            tangentialCoord_euclideanSplitJoin]⟩
      rw [IntegrableOn, euclideanSurfaceMeasure_def,
        Measure.restrict_restrict isOpen_ball.measurableSet, inter_comm, hset_eq,
        show (3 : ℕ) - 1 = 2 by norm_num]
      change IntegrableOn g
        (⇑e.symm.toIsometryEquiv '' (normalGraphEmbedding C.profile '' S_sub)) μHE[2]
      rw [(e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2).integrableOn_image
        e.symm.toHomeomorph.measurableEmbedding]
      have hfr2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hμ_eq : (μHE[2] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
          μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] := by rw [hfr2]
      rw [hμ_eq,
        integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
          hS_meas (fun ξ _ ↦ (hcd2.differentiable (by norm_num)) ξ)]
      have hdom_ball : IntegrableOn
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + M ^ 2) * C_b) * ‖ξ‖ ^ (-1 : ℝ))
          (ball (0 : EuclideanSpace ℝ (Fin 2)) r₀) volume :=
        (integrableOn_norm_rpow_ball
          (by norm_num : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < -1)).const_mul _
      refine Integrable.mono' (hdom_ball.mono_set fun _ hξ ↦ (mem_ofPred_eq.mp hξ).1.1) ?_ ?_
      · have hs0 : S_sub \ (S_sub \ {0}) ⊆ {0} := fun _ hz ↦ by
          by_contra h; exact hz.2 ⟨hz.1, h⟩
        rw [Measure.restrict_congr_set (ae_eq_set.mpr
          ⟨measure_mono_null hs0 (measure_singleton 0),
            measure_mono_null (by simp) (measure_singleton 0)⟩)]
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
          have hxy' : e.symm (normalGraphEmbedding C.profile ξ) = y := mem_singleton_iff.mp hxy
          have h0 : @euclideanSplitJoin 3 ξ (C.profile ξ) = 0 := by
            rw [← hto_fn, hxy', BoundaryGraphChart.toCoord_apply, hcent, sub_self, map_zero]
          have h1 := norm_tangentialCoord_le (@euclideanSplitJoin 3 ξ (C.profile ξ))
          rw [tangentialCoord_euclideanSplitJoin, h0, norm_zero] at h1
          exact norm_le_zero_iff.mp h1
        exact ((Real.continuous_sqrt.comp (continuous_const.add ((continuous_norm.pow 2).comp
          (hcd2.continuous_fderiv (by norm_num))))).continuousOn).smul
          (hg_cont.comp hmap_cont.continuousOn hmaps)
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
        have hsqrt_le : Real.sqrt (1 + ‖fderiv ℝ C.profile ξ‖ ^ 2) ≤ Real.sqrt (1 + M ^ 2) :=
          Real.sqrt_le_sqrt (by
            have hfd_le : ‖fderiv ℝ C.profile ξ‖ ≤ M := by
              rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by norm_num) ξ
            gcongr)
        have hg_le : |g x| ≤ C_b * ‖ξ‖ ^ (-1 : ℝ) := by
          refine (hCb x ⟨hx_mem.1, hxy⟩).trans ?_
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hCb_nn (norm_pos_iff.mpr hξ0) hnorm_ge
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        exact mul_le_mul hsqrt_le hg_le (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [← integrableOn_univ, ← union_compl_self (ball y r₀)]; exact h_near.union h_far
  · have hg_fr : ContinuousOn g (frontier Ω) :=
      hg_cont.mono fun x hx ↦ ⟨hx, fun hxy ↦ hy (hxy ▸ hx)⟩
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg_fr
    refine Integrable.mono' (integrable_const (max B 0))
      (by rw [euclideanSurfaceMeasure_def]
          exact hg_fr.aestronglyMeasurable isClosed_frontier.measurableSet) ?_
    rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hx ↦ (hB x hx).trans (le_max_left _ _)

/-- Integrability of each single-layer kernel product $G_{ij}(y, x) f_j(x)$ against
`euclideanSurfaceMeasure Ω` for a continuous boundary density $f$. -/
theorem integrable_stokesSingleLayer_mul
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (frontier Ω)) (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Integrable (fun x ↦ stokesletMatrix y x i j * (f x).ofLp j)
      (euclideanSurfaceMeasure Ω) := by
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hf)
  let B₀ : ℝ := max B 0
  have hcont : ContinuousOn (fun x ↦ stokesletMatrix y x i j * (f x).ofLp j)
      (frontier Ω \ {y}) := by
    refine ContinuousOn.mul (fun x hx ↦ ?_)
      (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
        hf).mono fun _ hz ↦ hz.1)
    have hxy : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx.2)
    have hc_sub : ContinuousAt (fun z ↦ y - z) x :=
      (continuous_const.sub continuous_id).continuousAt
    have hc_norm : ContinuousAt (fun z ↦ ‖y - z‖) x := continuous_norm.continuousAt.comp hc_sub
    rw [show (fun z ↦ stokesletMatrix y z i j) =
        (fun z ↦ (if i = j then (1 : ℝ) else 0) / ‖y - z‖) +
          fun z ↦ ((y - z).ofLp i * (y - z).ofLp j) / ‖y - z‖ ^ 3 from
      funext fun z ↦ stokesletMatrix_def y z i j]
    exact ((continuousAt_const.div hc_norm (norm_ne_zero_iff.mpr hxy)).add
      ((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
        hc_sub).mul
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
          hc_sub)).div
        (hc_norm.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hxy)))).continuousWithinAt
  refine integrable_frontier_of_inv_norm_bound hΩ y hcont (by positivity : 0 ≤ 2 * B₀) fun x hx ↦ ?_
  rw [abs_mul, div_eq_mul_inv]
  calc |stokesletMatrix y x i j| * |(f x).ofLp j|
      ≤ (2 / ‖y - x‖) * B₀ := mul_le_mul (abs_stokesletMatrix_le hx.2 i j)
          ((hB x hx.1).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    _ = 2 * B₀ * ‖y - x‖⁻¹ := by rw [div_eq_mul_inv]; ring

/-- Integrability of each double-layer kernel product
$\langle T_{ij\cdot}(y, x), \nu_\Omega(x) \rangle q_j(x)$ against `euclideanSurfaceMeasure Ω`
for a continuous boundary density $q$. -/
theorem integrable_stokesDoubleLayer_mul
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω)) (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Integrable (fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j)
      (euclideanSurfaceMeasure Ω) := by
  have := hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hqj : ContinuousOn (fun x ↦ (q x).ofLp j) (frontier Ω) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hq
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hqj
  by_cases hy : y ∈ frontier Ω
  · have h_int := hΩ.integrable_stresslet_frontier hy i j
    refine Integrable.mono' (h_int.norm.const_mul (max B 0)) (h_int.aestronglyMeasurable.mul
      (by rw [euclideanSurfaceMeasure_def]
          exact hqj.aestronglyMeasurable isClosed_frontier.measurableSet)) ?_
    rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left _ _)) (abs_nonneg _)
  · have hg_cont : ContinuousOn
        (fun x ↦ ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j)
        (frontier Ω) :=
      (((contDiffOn_stressletColVec y i j).continuousOn.mono fun x hx hxy ↦ hy (hxy ▸ hx)).inner
        hΩ.continuousOn_domainOutwardUnitNormal).mul hqj
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg_cont
    refine Integrable.mono' (integrable_const (max M 0)) (by
      rw [euclideanSurfaceMeasure_def]
      exact hg_cont.aestronglyMeasurable isClosed_frontier.measurableSet) ?_
    rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hx ↦ (hM x hx).trans (le_max_left _ _)

/-- Subtraction linearity of `stokesSingleLayerPotential` for continuous boundary densities. -/
theorem stokesSingleLayerPotential_sub
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf₁ : ContinuousOn f₁ (frontier Ω)) (hf₂ : ContinuousOn f₂ (frontier Ω))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesSingleLayerPotential Ω (f₁ - f₂) y =
      stokesSingleLayerPotential Ω f₁ y - stokesSingleLayerPotential Ω f₂ y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f₂,
    stokesSingleLayerPotential_add (fun i j ↦ integrable_stokesSingleLayer_mul hΩ hf₁ y i j)
      (fun i j ↦ integrable_stokesSingleLayer_mul hΩ (hf₂.const_smul (-1)) y i j),
    stokesSingleLayerPotential_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Subtraction linearity of `stokesDoubleLayerPotential` for continuous boundary densities. -/
theorem stokesDoubleLayerPotential_sub
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q₁ q₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq₁ : ContinuousOn q₁ (frontier Ω)) (hq₂ : ContinuousOn q₂ (frontier Ω))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerPotential Ω (q₁ - q₂) y =
      stokesDoubleLayerPotential Ω q₁ y - stokesDoubleLayerPotential Ω q₂ y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q₂,
    stokesDoubleLayerPotential_add (fun i j ↦ integrable_stokesDoubleLayer_mul hΩ hq₁ y i j)
      (fun i j ↦ integrable_stokesDoubleLayer_mul hΩ (hq₂.const_smul (-1)) y i j),
    stokesDoubleLayerPotential_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Boundary integrability and exact layer-potential formula for the normal Lorentz reciprocal
flux against the shifted fundamental Stokeslet solution. -/
theorem integrable_and_integral_lorentz_stokeslet_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ : ℝ} (hμ : μ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_cont : ContinuousOn u (frontier Ω))
    (hf_cont : ContinuousOn (newtonianCauchyTraction μ u p (domainOutwardUnitNormal Ω))
      (frontier Ω))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    let W := lorentzReciprocalFlux μ u
      (fun w ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (w - y))
      p (fun w ↦ stokesletPress 3 (EuclideanSpace.single i 1) (w - y))
    Integrable (fun x ↦ ⟪W x, domainOutwardUnitNormal Ω x⟫_ℝ) (euclideanSurfaceMeasure Ω) ∧
    ∫ x, ⟪W x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) =
      μ⁻¹ * (stokesSingleLayerPotential Ω
        (newtonianCauchyTraction μ u p (domainOutwardUnitNormal Ω)) y).ofLp i +
      (stokesDoubleLayerPotential Ω u y).ofLp i := by
  intro W
  let f := newtonianCauchyTraction μ u p (domainOutwardUnitNormal Ω)
  have hcongr : ∀ᵐ x ∂(euclideanSurfaceMeasure Ω),
      ⟪W x, domainOutwardUnitNormal Ω x⟫_ℝ =
        (8 * Real.pi * μ)⁻¹ * ∑ j : Fin 3, stokesletMatrix y x i j * (f x).ofLp j +
          (8 * Real.pi)⁻¹ * ∑ j : Fin 3,
            ⟪stressletColVec y i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (u x).ofLp j := by
    rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂μHE[2], x ≠ y := by
      rw [ae_iff]; simpa using euclideanHausdorffMeasure_two_singleton y
    filter_upwards [hne] with x hxy _
    exact inner_lorentzReciprocalFlux_stokeslet_eq hμ u p (domainOutwardUnitNormal Ω) hxy i
  have hint1 :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_stokesSingleLayer_mul hΩ hf_cont y i j).const_mul (8 * Real.pi * μ)⁻¹
  have hint2 :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_stokesDoubleLayer_mul hΩ hu_cont y i j).const_mul (8 * Real.pi)⁻¹
  refine ⟨(hint1.add hint2).congr (hcongr.mono fun _ h ↦ h.symm), ?_⟩
  rw [integral_congr_ae hcongr, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  simp only [stokesSingleLayerPotential_ofLp_apply, stokesDoubleLayerPotential_ofLp_apply]
  rw [mul_inv, mul_inv]; ring

end TauCeti.PDE
end
