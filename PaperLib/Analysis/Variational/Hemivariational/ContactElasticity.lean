/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Variational.Hemivariational.ContactTraceCompactness
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import PaperLib.Analysis.EllipticBoundarySystems.KornClampedProof
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Contact Elasticity, Bilateral Subspace, and Variational Steklov Eigenvalues

Reusable Sobolev, constitutive, boundary-trace, and variational spectral foundations for linear
elastic contact mechanics on bounded Lipschitz domains `Ω ⊆ ℝ^d` (`0 < d`), proved under standard
Lean axioms:

1. **Linear Elasticity Tensor & Bilinear Form**:
   `PaperLib.Variational.Hemivariational.IsElasticityTensor`,
   `PaperLib.Variational.Hemivariational.elasticityBilin`,
   `PaperLib.Variational.Hemivariational.elasticityBilin_symm`,
   `PaperLib.Variational.Hemivariational.elasticityBilin_coercive_strain`,
   `PaperLib.Variational.Hemivariational.isotropicElasticityTensor`,
   `PaperLib.Variational.Hemivariational.isElasticityTensor_isotropic`,
   `PaperLib.Variational.Hemivariational.isElasticityTensor_isotropic_min`,
   `PaperLib.Variational.Hemivariational.sum_isotropicElasticityTensor_two_mul_symm`,
   `PaperLib.Variational.Hemivariational.elasticityBilin_isotropic_eq`.
2. **Strain-Norm Clamped Hilbert Space**:
   `PaperLib.Variational.Hemivariational.ClampedStrainSpace`,
   `PaperLib.Variational.Hemivariational.clampedStrainEquiv`,
   `PaperLib.Variational.Hemivariational.clampedStrainToH1L`,
   `PaperLib.Variational.Hemivariational.clampedElasticityOp`,
   `PaperLib.Variational.Hemivariational.clampedElasticityOp_symm`,
   `PaperLib.Variational.Hemivariational.clampedElasticityOp_stronglyMonotone`,
   `PaperLib.Variational.Hemivariational.isCoercive_clampedElasticityOp`.
3. **Clamped Traces, Bilateral Contact Subspace `V₁`, and Load Functional**:
   `PaperLib.Variational.Hemivariational.clampedNormalTraceL`,
   `PaperLib.Variational.Hemivariational.clampedNormalTraceFin1L`,
   `PaperLib.Variational.Hemivariational.clampedTangentialTraceL`,
   `PaperLib.Variational.Hemivariational.bilateralSubmodule`,
   `PaperLib.Variational.Hemivariational.BilateralStrainSpace`,
   `PaperLib.Variational.Hemivariational.bilateralElasticityOp`,
   `PaperLib.Variational.Hemivariational.bilateralTangentialTraceL`,
   `PaperLib.Variational.Hemivariational.contactLoadFunctional`,
   `PaperLib.Variational.Hemivariational.bilateralLoadFunctional`.

## Main definitions

* `PaperLib.Variational.Hemivariational.IsElasticityTensor`,
  `PaperLib.Variational.Hemivariational.elasticityBilin`,
  `PaperLib.Variational.Hemivariational.isotropicElasticityTensor`: fourth-order linear elasticity
  tensors, associated continuous bilinear forms on `H¹(Ω; ℝ^d)`, and isotropic Hooke--Lamé tensors.
* `PaperLib.Variational.Hemivariational.ClampedStrainSpace`,
  `PaperLib.Variational.Hemivariational.clampedStrainLinear`,
  `PaperLib.Variational.Hemivariational.clampedStrainIsometry`,
  `PaperLib.Variational.Hemivariational.clampedStrainEquiv`,
  `PaperLib.Variational.Hemivariational.clampedStrainToH1L`,
  `PaperLib.Variational.Hemivariational.clampedElasticityOp`: strain-norm clamped Hilbert space,
  Korn topological equivalence, and clamped elasticity operator.
* `PaperLib.Variational.Hemivariational.clampedNormalTraceL`,
  `PaperLib.Variational.Hemivariational.clampedNormalTraceFin1L`,
  `PaperLib.Variational.Hemivariational.clampedTangentialTraceL`,
  `PaperLib.Variational.Hemivariational.bilateralSubmodule`,
  `PaperLib.Variational.Hemivariational.BilateralStrainSpace`,
  `PaperLib.Variational.Hemivariational.bilateralElasticityOp`,
  `PaperLib.Variational.Hemivariational.bilateralTangentialTraceL`,
  `PaperLib.Variational.Hemivariational.sobolevH1VecEuclidValueL`,
  `PaperLib.Variational.Hemivariational.contactLoadFunctional`,
  `PaperLib.Variational.Hemivariational.bilateralLoadFunctional`: clamped and bilateral contact
  boundary traces, bilateral subspace `V₁`, and body-force / surface-traction load functionals.

## Main results

* `PaperLib.Variational.Hemivariational.elasticityBilin_symm`,
  `PaperLib.Variational.Hemivariational.elasticityBilin_coercive_strain`,
  `PaperLib.Variational.Hemivariational.isElasticityTensor_isotropic_min`,
  `PaperLib.Variational.Hemivariational.isElasticityTensor_isotropic`,
  `PaperLib.Variational.Hemivariational.elasticityBilin_isotropic_eq`: symmetry, strain coercivity,
  and isotropic Hooke--Lamé admissibility and equivalence.
* `PaperLib.Variational.Hemivariational.clampedElasticityOp_symm`,
  `PaperLib.Variational.Hemivariational.clampedElasticityOp_stronglyMonotone`,
  `PaperLib.Variational.Hemivariational.isCoercive_clampedElasticityOp`,
  `PaperLib.Variational.Hemivariational.bilateralElasticityOp_symm`,
  `PaperLib.Variational.Hemivariational.bilateralElasticityOp_stronglyMonotone`: symmetry, strong
  monotonicity, and coercivity of the clamped and bilateral elasticity operators.
* `PaperLib.Variational.Hemivariational.isCompactOperator_clampedNormalTraceL`,
  `PaperLib.Variational.Hemivariational.isCompactOperator_clampedNormalTraceFin1L`,
  `PaperLib.Variational.Hemivariational.isCompactOperator_clampedTangentialTraceL`,
  `PaperLib.Variational.Hemivariational.isCompactOperator_bilateralTangentialTraceL`,
  `PaperLib.Variational.Hemivariational.contactLoadFunctional_apply`,
  `PaperLib.Variational.Hemivariational.bilateralLoadFunctional_apply`: compactness of clamped and
  bilateral traces and integral representations of contact load functionals.

## References

* W. Han, S. Migórski, and M. Sofonea, *A Class of Variational-Hemivariational Inequalities with
  Applications to Frictional Contact Problems*, SIAM J. Math. Anal. 46 (2014), no. 6, 3891–3912,
  DOI `10.1137/140963248`.
* W. Han and M. Sofonea, *Numerical analysis of hemivariational inequalities in contact mechanics*,
  Acta Numerica 28 (2019), 175–286, DOI `10.1017/s0962492919000023`.
* S. Migórski and A. Ochal, *Quasi-Static Hemivariational Inequality via Vanishing Acceleration
  Approach*, SIAM J. Math. Anal. 41 (2009), no. 4, 1415–1435, DOI `10.1137/080733231`.
* G. Duvaut and J. L. Lions, *Inequalities in Mechanics and Physics*, Springer, 1976,
  ISBN `9783642661679`.
* I. R. Ionescu and M. Sofonea, *Functional and Numerical Methods in Viscoplasticity*,
  Oxford University Press, 1993, ISBN `9780198535904`.
* Jianguo Huang, Chunmei Wang, Haoqin Wang, *Adaptive Learning on the Grids for Elliptic
  Hemivariational Inequalities*, arXiv:2104.04881 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Variational.Hemivariational

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Section 1: Linear Elasticity Tensor and Continuous Bilinear Form -/

section ElasticityTensor

variable {d : ℕ}

/-- Pointwise-stable, symmetric, `L^∞`-bounded fourth-order linear elasticity tensor
`ℱ : Ω → ℝ^{d×d×d×d}` with coercivity constant `m_ℱ > 0` on symmetric `d × d` strain matrices. -/
def IsElasticityTensor (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ) (m_ℱ : ℝ) : Prop :=
  0 < m_ℱ ∧
  (∀ i j k l : Fin d,
    AEMeasurable (fun x ↦ ℱ x i j k l)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
  (∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ∀ i j k l : Fin d, |ℱ x i j k l| ≤ M) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ∀ i j k l : Fin d, ℱ x i j k l = ℱ x j i k l ∧ ℱ x i j k l = ℱ x k l i j) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ∀ σ : Fin d → Fin d → ℝ, (∀ i j : Fin d, σ i j = σ j i) →
      m_ℱ * (∑ i : Fin d, ∑ j : Fin d, (σ i j) ^ 2) ≤
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          ℱ x i j k l * σ k l * σ i j)

/-- Definitional unfolding of `IsElasticityTensor`. -/
theorem isElasticityTensor_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ) (m_ℱ : ℝ) :
    IsElasticityTensor Ω ℱ m_ℱ ↔
      0 < m_ℱ ∧
      (∀ i j k l : Fin d,
        AEMeasurable (fun x ↦ ℱ x i j k l)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ i j k l : Fin d, |ℱ x i j k l| ≤ M) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ i j k l : Fin d, ℱ x i j k l = ℱ x j i k l ∧ ℱ x i j k l = ℱ x k l i j) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ σ : Fin d → Fin d → ℝ, (∀ i j : Fin d, σ i j = σ j i) →
          m_ℱ * (∑ i : Fin d, ∑ j : Fin d, (σ i j) ^ 2) ≤
            ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              ℱ x i j k l * σ k l * σ i j) :=
  Iff.rfl

private lemma memLp_top_elasticity_entry {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) (i j k l : Fin d) :
    MemLp (fun x ↦ ℱ x i j k l) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rcases hℱ with ⟨_, hmeas, ⟨M, _, hM⟩, _, _⟩
  exact memLp_top_of_bound (hmeas i j k l).aestronglyMeasurable M
    (hM.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx i j k l)

private def lpWeightedBilin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℝ} (ha : MemLp a ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2).comp
    (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2) (ha.toLp a))

private lemma lpWeightedBilin_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℝ} (ha : MemLp a ∞ μ) (f g : Lp ℝ 2 μ) :
    lpWeightedBilin ha f g = ∫ x, a x * f x * g x ∂μ := by
  rw [lpWeightedBilin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (ha.toLp a) f,
    ha.coeFn_toLp] with x hx ha_eq
  simp [hx, ha_eq, mul_assoc]

private lemma integrable_weighted_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℝ} (ha : MemLp a ∞ μ) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ a x * f x * g x) μ := by
  have h1 : MemLp (fun x ↦ a x * f x) 2 μ := by
    simpa using (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (p := ∞) (q := 2) 2 ha (Lp.memLp f)
  have h2 : MemLp (fun x ↦ (a x * f x) * g x) 1 μ := by
    simpa using (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (p := 2) (q := 2) 1 h1 (Lp.memLp g)
  exact memLp_one_iff_integrable.mp h2

private lemma integral_sum_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Fin d → Fin d → Fin d → Fin d → α → ℝ}
    (hF : ∀ i j k l : Fin d, Integrable (F i j k l) μ) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, ∫ x, F i j k l x ∂μ) =
      ∫ x, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, F i j k l x ∂μ := by
  have h3 (i j k : Fin d) : Integrable (fun x ↦ ∑ l : Fin d, F i j k l x) μ :=
    integrable_finsetSum Finset.univ fun l _ ↦ hF i j k l
  have h2 (i j : Fin d) : Integrable (fun x ↦ ∑ k : Fin d, ∑ l : Fin d, F i j k l x) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ h3 i j k
  have h1 (i : Fin d) :
      Integrable (fun x ↦ ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, F i j k l x) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ h2 i j
  symm
  rw [integral_finsetSum Finset.univ fun i _ ↦ h1 i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ h2 i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ h3 i j k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_finsetSum Finset.univ fun l _ ↦ hF i j k l

private lemma integral_sum_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Fin d → Fin d → α → ℝ}
    (hF : ∀ i j : Fin d, Integrable (F i j) μ) :
    (∑ i : Fin d, ∑ j : Fin d, ∫ x, F i j x ∂μ) =
      ∫ x, ∑ i : Fin d, ∑ j : Fin d, F i j x ∂μ := by
  have h1 (i : Fin d) : Integrable (fun x ↦ ∑ j : Fin d, F i j x) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ hF i j
  symm
  rw [integral_finsetSum Finset.univ fun i _ ↦ h1 i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_finsetSum Finset.univ fun j _ ↦ hF i j

/-- Continuous linear-elasticity bilinear form on `H¹(Ω; ℝ^d)` associated to an elasticity tensor
`ℱ`: `elasticityBilin hℱ u v = ∑_{i,j,k,l} ∫_Ω ℱ_{ijkl}(x) ε_{kl}(u)(x) ε_{ij}(v)(x) dx`. -/
def elasticityBilin {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) :
    SobolevH1Vec Ω →L[ℝ] SobolevH1Vec Ω →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
    (lpWeightedBilin (memLp_top_elasticity_entry hℱ i j k l)).bilinearComp
      ((PiLp.proj 2 _ l).comp ((PiLp.proj 2 _ k).comp (sobolevSymmStrainL (Ω := Ω))))
      ((PiLp.proj 2 _ j).comp ((PiLp.proj 2 _ i).comp (sobolevSymmStrainL (Ω := Ω))))

/-- Componentwise integral formula for `elasticityBilin`. -/
@[simp]
theorem elasticityBilin_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) (u v : SobolevH1Vec Ω) :
    elasticityBilin hℱ u v =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x := by
  simp only [elasticityBilin, sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    lpWeightedBilin_apply]

/-- Integral representation of `elasticityBilin` with the finite index summation inside the
domain integral `(ℱ(ε(u)), ε(v))_Q`. -/
theorem elasticityBilin_eq_integral_sum {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) (u v : SobolevH1Vec Ω) :
    elasticityBilin hℱ u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x := by
  rw [elasticityBilin_apply]
  exact integral_sum_four fun i j k l ↦
    integrable_weighted_prod (memLp_top_elasticity_entry hℱ i j k l)
      (sobolevSymmStrainL u k l) (sobolevSymmStrainL v i j)

/-- Major symmetry `ℱ_{ijkl} = ℱ_{klij}` makes `elasticityBilin` symmetric on `H¹(Ω; ℝ^d)`. -/
theorem elasticityBilin_symm {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) (u v : SobolevH1Vec Ω) :
    elasticityBilin hℱ u v = elasticityBilin hℱ v u := by
  rw [elasticityBilin_eq_integral_sum, elasticityBilin_eq_integral_sum]
  refine integral_congr_ae ?_
  filter_upwards [hℱ.2.2.2.1] with x hsymm
  calc (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x)
      = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x :=
        Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          ℱ x k l i j * sobolevSymmStrainL v i j x * sobolevSymmStrainL u k l x := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hsymm i j k l).2]; ring

/-- Strain coercivity of `elasticityBilin`: `m_ℱ * ‖ε(u)‖_{L²(Ω)}^2 ≤ elasticityBilin hℱ u u`. -/
theorem elasticityBilin_coercive_strain {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) (u : SobolevH1Vec Ω) :
    m_ℱ * ‖sobolevSymmStrainL u‖ ^ 2 ≤ elasticityBilin hℱ u u := by
  have hint_ij (i j : Fin d) :
      Integrable (fun x ↦ (sobolevSymmStrainL u i j x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (sobolevSymmStrainL u i j)).norm.integrable_sq).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hnorm_sq : ‖sobolevSymmStrainL u‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hrow (i : Fin d) : ‖sobolevSymmStrainL u i‖ ^ 2 =
        ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (sobolevSymmStrainL u i j x) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq (sobolevSymmStrainL u i j)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    simp_rw [hrow]
    exact integral_sum_two hint_ij
  have hint_lhs :
      Integrable (fun x ↦ m_ℱ * ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j).const_mul m_ℱ
  have hint_rhs :
      Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL u i j x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦
            integrable_weighted_prod (memLp_top_elasticity_entry hℱ i j k l)
              (sobolevSymmStrainL u k l) (sobolevSymmStrainL u i j)
  have hsymm_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j : Fin d, sobolevSymmStrainL u i j x = sobolevSymmStrainL u j i x := by
    refine Eventually.of_forall fun x i j ↦ ?_
    rw [sobolevSymmStrainL_symm u i j]
  rw [hnorm_sq, ← integral_const_mul, elasticityBilin_eq_integral_sum]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hℱ.2.2.2.2, hsymm_ae] with x hcoerc hsymm
  exact hcoerc (fun i j ↦ sobolevSymmStrainL u i j x) hsymm

/-- Constant fourth-order isotropic Hooke--Lamé elasticity tensor
`ℱ_{ijkl} = λ δ_{ij} δ_{kl} + μ (δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
def isotropicElasticityTensor (lam mu : ℝ) : Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun i j k l ↦
    lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      mu * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0))

/-- Entrywise evaluation formula for `isotropicElasticityTensor`. -/
theorem isotropicElasticityTensor_apply (lam mu : ℝ) (i j k l : Fin d) :
    isotropicElasticityTensor lam mu i j k l =
      lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
        mu * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  rfl

/-- Action of `isotropicElasticityTensor` on any symmetric `d × d` matrix `σ`:
`(ℱ σ)_{ij} = λ (tr σ) δ_{ij} + 2 μ σ_{ij}`. -/
theorem sum_isotropicElasticityTensor_mul_symm (lam mu : ℝ)
    {σ : Fin d → Fin d → ℝ} (hσ : ∀ i j : Fin d, σ i j = σ j i) (i j : Fin d) :
    (∑ k : Fin d, ∑ l : Fin d, isotropicElasticityTensor lam mu i j k l * σ k l) =
      lam * (∑ k : Fin d, σ k k) * (if i = j then 1 else 0) + 2 * mu * σ i j := by
  have h1 :
      (∑ k : Fin d, ∑ l : Fin d,
        lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) * σ k l) =
      lam * (∑ k : Fin d, σ k k) * (if i = j then 1 else 0) := by
    have hinner (k : Fin d) :
        (∑ l : Fin d, lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) * σ k l) =
          lam * (if i = j then 1 else 0) * σ k k := by
      have hcongr :
          (∑ l : Fin d, lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) * σ k l) =
          ∑ l : Fin d, if k = l then lam * (if i = j then 1 else 0) * σ k l else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq Finset.univ k]; simp
    simp_rw [hinner, ← Finset.mul_sum]; ring
  have h2 :
      (∑ k : Fin d, ∑ l : Fin d,
        mu * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) * σ k l) =
      mu * σ i j := by
    have hinner (k : Fin d) :
        (∑ l : Fin d, mu * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) * σ k l) =
          if i = k then mu * σ k j else 0 := by
      have hcongr :
          (∑ l : Fin d, mu * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) * σ k l) =
          ∑ l : Fin d, if j = l then (if i = k then mu * σ k l else 0) else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq Finset.univ j]; simp
    simp_rw [hinner, Finset.sum_ite_eq Finset.univ i]; simp
  have h3 :
      (∑ k : Fin d, ∑ l : Fin d,
        mu * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) * σ k l) =
      mu * σ i j := by
    have hinner (k : Fin d) :
        (∑ l : Fin d, mu * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) * σ k l) =
          if j = k then mu * σ k i else 0 := by
      have hcongr :
          (∑ l : Fin d, mu * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) * σ k l) =
          ∑ l : Fin d, if i = l then (if j = k then mu * σ k l else 0) else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq Finset.univ i]; simp
    simp_rw [hinner, Finset.sum_ite_eq Finset.univ j]; simp [hσ j i]
  have hsplit :
      (∑ k : Fin d, ∑ l : Fin d, isotropicElasticityTensor lam mu i j k l * σ k l) =
      (∑ k : Fin d, ∑ l : Fin d,
        lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) * σ k l) +
      (∑ k : Fin d, ∑ l : Fin d,
        mu * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) * σ k l) +
      (∑ k : Fin d, ∑ l : Fin d,
        mu * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) * σ k l) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp only [isotropicElasticityTensor]; ring
  rw [hsplit, h1, h2, h3]; ring

/-- Planar (`d = 2`) constitutive formula for `isotropicElasticityTensor`:
`(ℱ σ)_{ij} = λ (σ_{00} + σ_{11}) δ_{ij} + 2 μ σ_{ij}` for every symmetric `2 × 2` matrix `σ`,
matching the planar plane-stress and plane-strain constitutive laws. -/
theorem sum_isotropicElasticityTensor_two_mul_symm (lam mu : ℝ)
    {σ : Fin 2 → Fin 2 → ℝ} (hσ : ∀ i j : Fin 2, σ i j = σ j i) (i j : Fin 2) :
    (∑ k : Fin 2, ∑ l : Fin 2, isotropicElasticityTensor lam mu i j k l * σ k l) =
      lam * (σ 0 0 + σ 1 1) * (if i = j then 1 else 0) + 2 * mu * σ i j := by
  rw [sum_isotropicElasticityTensor_mul_symm lam mu hσ i j, Fin.sum_univ_two]

/-- Quadratic form identity for `isotropicElasticityTensor` on symmetric `d × d` matrices:
`∑_{i,j,k,l} ℱ_{ijkl} σ_{kl} σ_{ij} = λ (tr σ)^2 + 2 μ ∑_{i,j} σ_{ij}^2`. -/
theorem sum_isotropicElasticityTensor_quad_symm (lam mu : ℝ)
    {σ : Fin d → Fin d → ℝ} (hσ : ∀ i j : Fin d, σ i j = σ j i) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      isotropicElasticityTensor lam mu i j k l * σ k l * σ i j) =
      lam * (∑ i : Fin d, σ i i) ^ 2 + 2 * mu * ∑ i : Fin d, ∑ j : Fin d, (σ i j) ^ 2 := by
  have h1 :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        isotropicElasticityTensor lam mu i j k l * σ k l * σ i j) =
      ∑ i : Fin d, ∑ j : Fin d,
        (lam * (∑ k : Fin d, σ k k) * (if i = j then 1 else 0) + 2 * mu * σ i j) * σ i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hfactor :
        (∑ k : Fin d, ∑ l : Fin d,
          isotropicElasticityTensor lam mu i j k l * σ k l * σ i j) =
        (∑ k : Fin d, ∑ l : Fin d, isotropicElasticityTensor lam mu i j k l * σ k l) * σ i j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hfactor, sum_isotropicElasticityTensor_mul_symm lam mu hσ i j]
  rw [h1]
  have htr :
      (∑ i : Fin d, ∑ j : Fin d,
        lam * (∑ k : Fin d, σ k k) * (if i = j then 1 else 0) * σ i j) =
      lam * (∑ i : Fin d, σ i i) ^ 2 := by
    have hinner (i : Fin d) :
        (∑ j : Fin d, lam * (∑ k : Fin d, σ k k) * (if i = j then 1 else 0) * σ i j) =
          lam * (∑ k : Fin d, σ k k) * σ i i := by
      have hcongr :
          (∑ j : Fin d, lam * (∑ k : Fin d, σ k k) * (if i = j then 1 else 0) * σ i j) =
          ∑ j : Fin d, if i = j then lam * (∑ k : Fin d, σ k k) * σ i j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq Finset.univ i]; simp
    simp_rw [hinner, ← Finset.mul_sum]; ring
  have h2 :
      (∑ i : Fin d, ∑ j : Fin d, 2 * mu * σ i j * σ i j) =
        2 * mu * ∑ i : Fin d, ∑ j : Fin d, (σ i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [htr, h2]

private lemma isotropicElasticityTensor_symm (lam mu : ℝ) (i j k l : Fin d) :
    isotropicElasticityTensor lam mu i j k l = isotropicElasticityTensor lam mu j i k l ∧
      isotropicElasticityTensor lam mu i j k l = isotropicElasticityTensor lam mu k l i j := by
  have hd1 (a b : Fin d) : (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h; simp [h, h']
  dsimp only [isotropicElasticityTensor]
  constructor
  · rw [hd1 i j]; ring
  · rw [hd1 i k, hd1 j l, hd1 i l, hd1 j k]; ring

/-- General thermodynamic admissibility of `isotropicElasticityTensor`: for `0 < mu` and
`0 < 2 * mu + d * lam`, the constant tensor `isotropicElasticityTensor lam mu` satisfies
`IsElasticityTensor` with sharp constant `min (2 * mu) (2 * mu + d * lam)`. -/
theorem isElasticityTensor_isotropic_min (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {lam mu : ℝ} (hmu : 0 < mu) (hbulk : 0 < 2 * mu + (d : ℝ) * lam) :
    IsElasticityTensor Ω (fun _ ↦ isotropicElasticityTensor lam mu)
      (min (2 * mu) (2 * mu + (d : ℝ) * lam)) := by
  refine ⟨lt_min (by linarith) hbulk, fun _ _ _ _ ↦ aemeasurable_const, ?_, ?_, ?_⟩
  · refine ⟨|lam| + 2 * |mu|, by positivity, Eventually.of_forall fun _ i j k l ↦ ?_⟩
    dsimp only
    set A : ℝ := (if i = j then 1 else 0) * (if k = l then 1 else 0)
    set B : ℝ := (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0)
    have hA : |A| ≤ 1 := by dsimp only [A]; split_ifs <;> norm_num
    have hB : |B| ≤ 2 := by dsimp only [B]; split_ifs <;> norm_num
    have heq : isotropicElasticityTensor lam mu i j k l = lam * A + mu * B := by
      dsimp only [isotropicElasticityTensor, A, B]; ring
    rw [heq]
    calc |lam * A + mu * B| ≤ |lam * A| + |mu * B| := abs_add_le _ _
      _ = |lam| * |A| + |mu| * |B| := by rw [abs_mul lam A, abs_mul mu B]
      _ ≤ |lam| * 1 + |mu| * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
      _ = |lam| + 2 * |mu| := by ring
  · exact Eventually.of_forall fun _ i j k l ↦ isotropicElasticityTensor_symm lam mu i j k l
  · refine Eventually.of_forall fun _ σ hσ ↦ ?_
    rw [sum_isotropicElasticityTensor_quad_symm lam mu hσ]
    have htr_le : (∑ i : Fin d, σ i i) ^ 2 ≤
        (d : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (σ i j) ^ 2 := by
      have hcs : (∑ i : Fin d, σ i i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (σ i i) ^ 2 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ σ i i)
      refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
      exact Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (f := fun j : Fin d ↦ (σ i j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rcases le_or_gt 0 lam with hlam | hlam
    · nlinarith [mul_nonneg hlam (sq_nonneg (∑ i : Fin d, σ i i)),
        min_le_left (2 * mu) (2 * mu + (d : ℝ) * lam),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (σ i j)]
    · nlinarith [mul_le_mul_of_nonpos_left htr_le hlam.le,
        min_le_right (2 * mu) (2 * mu + (d : ℝ) * lam),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (σ i j)]

/-- Standard Lamé admissibility of `isotropicElasticityTensor`: for `0 < mu` and `0 ≤ lam`,
`isotropicElasticityTensor lam mu` satisfies `IsElasticityTensor` with coercivity constant
`2 * mu`. -/
theorem isElasticityTensor_isotropic (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 ≤ lam) :
    IsElasticityTensor Ω (fun _ ↦ isotropicElasticityTensor lam mu) (2 * mu) := by
  have hbulk : 2 * mu ≤ 2 * mu + (d : ℝ) * lam :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg d) hlam)
  have hmin : min (2 * mu) (2 * mu + (d : ℝ) * lam) = 2 * mu := min_eq_left hbulk
  exact hmin ▸ isElasticityTensor_isotropic_min Ω hmu (by linarith)

private lemma integral_const_mul_lp2_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) (f g : Lp ℝ 2 μ) :
    ∫ x, c * f x * g x ∂μ = c * ⟪f, g⟫_ℝ := by
  have h1 : (fun x ↦ c * f x * g x) = fun x ↦ c * (f x * g x) := funext fun _ ↦ mul_assoc _ _ _
  rw [h1, integral_const_mul, L2.inner_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

private lemma sum_isotropic_inner_matrix (lam mu : ℝ)
    {I : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hI : ∀ k l i j : Fin d, I k l i j = I l k i j) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      isotropicElasticityTensor lam mu i j k l * I k l i j) =
      2 * mu * (∑ i : Fin d, ∑ j : Fin d, I i j i j) +
        lam * (∑ k : Fin d, ∑ i : Fin d, I k k i i) := by
  have hrow (i j : Fin d) :
      (∑ k : Fin d, ∑ l : Fin d, isotropicElasticityTensor lam mu i j k l * I k l i j) =
      lam * (∑ k : Fin d, I k k i j) * (if i = j then 1 else 0) + 2 * mu * I i j i j :=
    sum_isotropicElasticityTensor_mul_symm lam mu (fun k l ↦ hI k l i j) i j
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlam_eq :
      (∑ i : Fin d, ∑ j : Fin d, lam * (∑ k : Fin d, I k k i j) * (if i = j then 1 else 0)) =
      lam * ∑ k : Fin d, ∑ i : Fin d, I k k i i := by
    have hi (i : Fin d) :
        (∑ j : Fin d, lam * (∑ k : Fin d, I k k i j) * (if i = j then 1 else 0)) =
        lam * ∑ k : Fin d, I k k i i := by
      have hc :
          (∑ j : Fin d, lam * (∑ k : Fin d, I k k i j) * (if i = j then 1 else 0)) =
          ∑ j : Fin d, if i = j then lam * ∑ k : Fin d, I k k i j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hc, Finset.sum_ite_eq Finset.univ i]; simp
    simp_rw [hi, ← Finset.mul_sum]
    exact congrArg (lam * ·) Finset.sum_comm
  rw [hlam_eq]; ring

private lemma elasticityBilin_const_eq_sum_inner {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C : Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω (fun _ ↦ C) m_ℱ) (u v : SobolevH1Vec Ω) :
    elasticityBilin hℱ u v =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        C i j k l * ⟪sobolevSymmStrainL u k l, sobolevSymmStrainL v i j⟫_ℝ := by
  refine (elasticityBilin_apply hℱ u v).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      integral_const_mul_lp2_mul (C i j k l) _ _

private lemma isotropicElasticBilin_eq_sum_inner {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (mu lam : ℝ) (u v : SobolevH1Vec Ω) :
    isotropicElasticBilin mu lam u v =
      2 * mu * (∑ i : Fin d, ∑ j : Fin d,
        ⟪sobolevSymmStrainL u i j, sobolevSymmStrainL v i j⟫_ℝ) +
      lam * (∑ k : Fin d, ∑ i : Fin d,
        ⟪sobolevSymmStrainL u k k, sobolevSymmStrainL v i i⟫_ℝ) := by
  have hdiv : ⟪sobolevDivL u, sobolevDivL v⟫_ℝ =
      ∑ k : Fin d, ∑ i : Fin d, ⟪sobolevSymmStrainL u k k, sobolevSymmStrainL v i i⟫_ℝ := by
    have hsum (w : SobolevH1Vec Ω) : sobolevDivL w = ∑ i : Fin d, sobolevSymmStrainL w i i :=
      (sobolevDivL_apply w).trans
        (Finset.sum_congr rfl fun i _ ↦ (sobolevSymmStrainL_diag w i).symm)
    exact (congrArg₂ (⟪·, ·⟫_ℝ) (hsum u) (hsum v)).trans
      ((sum_inner _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ inner_sum _ _ _))
  have hstrain : ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪sobolevSymmStrainL u i j, sobolevSymmStrainL v i j⟫_ℝ :=
    (PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun i _ ↦ PiLp.inner_apply _ _)
  exact (isotropicElasticBilin_apply mu lam u v).trans
    (congrArg₂ (· + ·) (congrArg ((2 * mu) * ·) hstrain) (congrArg (lam * ·) hdiv))

/-- Agreement between `elasticityBilin` for `isotropicElasticityTensor lam mu` and the Hooke--Lamé
form `isotropicElasticBilin mu lam`. -/
theorem elasticityBilin_isotropic_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} {lam mu m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω (fun _ ↦ isotropicElasticityTensor lam mu) m_ℱ)
    (u v : SobolevH1Vec Ω) :
    elasticityBilin hℱ u v = isotropicElasticBilin mu lam u v :=
  (elasticityBilin_const_eq_sum_inner hℱ u v).trans <|
    (sum_isotropic_inner_matrix lam mu fun k l i j ↦
      congrArg (⟪·, sobolevSymmStrainL v i j⟫_ℝ) (sobolevSymmStrainL_symm u k l)).trans
      (isotropicElasticBilin_eq_sum_inner mu lam u v).symm

end ElasticityTensor

/-! ### Section 2: Strain-Norm Clamped Hilbert Space `ClampedStrainSpace` -/

section ClampedStrainSpace

variable {d : ℕ}

/-- Clamped vector Sobolev space `V = {v ∈ H¹(Ω; ℝ^d) : v = 0 on Γ_D}` equipped with the symmetric
strain inner product `(u, v)_V = ∫_Ω ε(u) : ε(v) dx` and norm `‖v‖_V = ‖ε(v)‖_{L²(Ω)}`, proved to
be a complete real Hilbert space via `korn_first_clamped_inequality_proof`. -/
@[ext]
structure ClampedStrainSpace (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) where
  /-- Underlying mixed-Dirichlet Sobolev vector field in `MixedDirichletH1Vec hd hΩ ΓD`. -/
  val : MixedDirichletH1Vec hd hΩ ΓD

section InstancesAndEquiv

variable {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {ΓD : Set (EuclideanSpace ℝ (Fin d))}
  {hΓD_meas : MeasurableSet ΓD}
  {hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD}

/-- Additive commutative group structure on `ClampedStrainSpace` induced from `MixedDirichletH1Vec`.
-/
instance instAddCommGroupClampedStrainSpace :
    AddCommGroup (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  Equiv.addCommGroup
    { toFun := ClampedStrainSpace.val
      invFun := ClampedStrainSpace.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Real module structure on `ClampedStrainSpace` induced from `MixedDirichletH1Vec`. -/
instance instModuleClampedStrainSpace :
    Module ℝ (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  AddEquiv.module ℝ
    { toFun := ClampedStrainSpace.val
      invFun := ClampedStrainSpace.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

@[simp]
theorem ClampedStrainSpace.val_zero :
    (0 : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val = 0 := rfl

@[simp]
theorem ClampedStrainSpace.val_add
    (u v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    (u + v).val = u.val + v.val := rfl

@[simp]
theorem ClampedStrainSpace.val_neg
    (u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    (-u).val = -u.val := rfl

@[simp]
theorem ClampedStrainSpace.val_sub
    (u v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    (u - v).val = u.val - v.val := rfl

@[simp]
theorem ClampedStrainSpace.val_smul (c : ℝ)
    (u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    (c • u).val = c • u.val := rfl

/-- Underlying linear strain map `ClampedStrainSpace →ₗ[ℝ] L²(Ω; ℝ^{d×d})`. -/
@[expose]
def clampedStrainLinear :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →ₗ[ℝ]
      PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) where
  toFun u := sobolevSymmStrainL (u.val : SobolevH1Vec Ω)
  map_add' u v := map_add sobolevSymmStrainL (u.val : SobolevH1Vec Ω) (v.val : SobolevH1Vec Ω)
  map_smul' c u := map_smul sobolevSymmStrainL c (u.val : SobolevH1Vec Ω)

@[simp]
theorem clampedStrainLinear_apply
    (u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedStrainLinear u = sobolevSymmStrainL (u.val : SobolevH1Vec Ω) :=
  rfl

/-- Injectivity of `clampedStrainLinear` via `korn_first_clamped_inequality_proof`. -/
theorem clampedStrainLinear_injective :
    Function.Injective
      (clampedStrainLinear (hd := hd) (hΩ := hΩ) (hconn := hconn)
        (hΓD_meas := hΓD_meas) (hΓD_sub := hΓD_sub) (hΓD_pos := hΓD_pos)) := by
  intro u v huv
  obtain ⟨C, hC, hKorn⟩ :=
    korn_first_clamped_inequality_proof hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  have hsub : sobolevSymmStrainL (((u - v).val : MixedDirichletH1Vec hd hΩ ΓD) :
      SobolevH1Vec Ω) = 0 := by
    change sobolevSymmStrainL ((u.val : SobolevH1Vec Ω) - (v.val : SobolevH1Vec Ω)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr huv
  have hle := hKorn (u - v).val
  rw [hsub, norm_zero, zero_pow two_ne_zero] at hle
  have hsq0 : ‖(u - v).val‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hC
  exact sub_eq_zero.mp (ClampedStrainSpace.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))))

/-- Strain-norm `NormedAddCommGroup` structure on `ClampedStrainSpace`. -/
instance instNormedAddCommGroupClampedStrainSpace :
    NormedAddCommGroup (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  fast_instance% NormedAddCommGroup.induced
    (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) _
    clampedStrainLinear clampedStrainLinear_injective

/-- Strain-inner-product `InnerProductSpace ℝ` structure on `ClampedStrainSpace`. -/
instance instInnerProductSpaceClampedStrainSpace :
    InnerProductSpace ℝ (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  fast_instance% InnerProductSpace.induced clampedStrainLinear

/-- Exact strain norm formula `‖v‖_V = ‖sobolevSymmStrainL v.val‖` on `ClampedStrainSpace`. -/
@[simp]
theorem norm_clampedStrainSpace
    (v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    ‖v‖ = ‖sobolevSymmStrainL (v.val : SobolevH1Vec Ω)‖ :=
  rfl

/-- Exact strain inner product formula on `ClampedStrainSpace`. -/
@[simp]
theorem inner_clampedStrainSpace
    (u v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    ⟪u, v⟫_ℝ =
      ⟪sobolevSymmStrainL (u.val : SobolevH1Vec Ω),
        sobolevSymmStrainL (v.val : SobolevH1Vec Ω)⟫_ℝ :=
  rfl

/-- Linear isometry embedding `ClampedStrainSpace →ₗᵢ[ℝ] L²(Ω; ℝ^{d×d})` via `sobolevSymmStrainL`.
-/
def clampedStrainIsometry :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) where
  toLinearMap := clampedStrainLinear
  norm_map' _ := rfl

/-- Evaluation formula for `clampedStrainIsometry`. -/
theorem clampedStrainIsometry_apply
    (u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedStrainIsometry u = sobolevSymmStrainL (u.val : SobolevH1Vec Ω) := by
  rfl

private lemma continuous_clampedStrain_val :
    Continuous (ClampedStrainSpace.val :
      ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos → MixedDirichletH1Vec hd hΩ ΓD) := by
  obtain ⟨C, hC, hKorn⟩ :=
    korn_first_clamped_inequality_proof hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  let f : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →ₗ[ℝ]
      MixedDirichletH1Vec hd hΩ ΓD :=
    { toFun := ClampedStrainSpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hf : ∀ u, ‖f u‖ ≤ (Real.sqrt C)⁻¹ * ‖u‖ := fun u ↦ by
    have hsqrt_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    refine (le_inv_mul_iff₀ hsqrt_pos).mpr ?_
    refine le_of_sq_le_sq ?_ (norm_nonneg u)
    rw [mul_pow, Real.sq_sqrt hC.le, norm_clampedStrainSpace]
    exact hKorn u.val
  exact (f.mkContinuous (Real.sqrt C)⁻¹ hf).continuous

private lemma continuous_clampedStrain_mk :
    Continuous (ClampedStrainSpace.mk :
      MixedDirichletH1Vec hd hΩ ΓD → ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) := by
  let g : MixedDirichletH1Vec hd hΩ ΓD →ₗ[ℝ]
      ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos :=
    { toFun := ClampedStrainSpace.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hg : ∀ u, ‖g u‖ ≤ 1 * ‖u‖ := fun u ↦ by
    rw [one_mul]
    change ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ≤ ‖u‖
    have hgrad : ‖sobolevGradL (u : SobolevH1Vec Ω)‖ ≤ ‖(u : SobolevH1Vec Ω)‖ :=
      le_of_sq_le_sq (by
        rw [norm_sobolevH1Vec_sq_eq]
        linarith [sq_nonneg ‖sobolevH1VecValueL (u : SobolevH1Vec Ω)‖])
        (norm_nonneg (u : SobolevH1Vec Ω))
    exact (norm_sobolevSymmStrainL_le_norm_sobolevGradL (u : SobolevH1Vec Ω)).trans
      (hgrad.trans_eq (Submodule.norm_coe u))
  exact (g.mkContinuous 1 hg).continuous

/-- **Topological equivalence `clampedStrainEquiv : ClampedStrainSpace ≃L[ℝ] MixedDirichletH1Vec`**:
proved via `korn_first_clamped_inequality_proof`. -/
def clampedStrainEquiv (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos ≃L[ℝ]
      MixedDirichletH1Vec hd hΩ ΓD where
  toFun := ClampedStrainSpace.val
  invFun := ClampedStrainSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_clampedStrain_val
  continuous_invFun := continuous_clampedStrain_mk

@[simp]
theorem clampedStrainEquiv_apply
    (u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedStrainEquiv hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos u = u.val := by
  rfl

@[simp]
theorem clampedStrainEquiv_symm_apply_val (u : MixedDirichletH1Vec hd hΩ ΓD) :
    ((clampedStrainEquiv hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).symm u).val = u := by
  rfl

/-- **Completeness of `ClampedStrainSpace`**: `MixedDirichletH1Vec hd hΩ ΓD` is a closed subspace
of `H¹(Ω; ℝ^d)`, hence complete, and `clampedStrainEquiv` transfers completeness uniformly. -/
instance instCompleteSpaceClampedStrainSpace :
    CompleteSpace (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  ({ toEquiv := (clampedStrainEquiv hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).symm.toEquiv
     uniformContinuous_toFun :=
       (clampedStrainEquiv hd hΩ hconn hΓD_meas hΓD_sub
         hΓD_pos).symm.toContinuousLinearMap.uniformContinuous
     uniformContinuous_invFun :=
       (clampedStrainEquiv hd hΩ hconn hΓD_meas hΓD_sub
         hΓD_pos).toContinuousLinearMap.uniformContinuous } :
    MixedDirichletH1Vec hd hΩ ΓD ≃ᵤ
      ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).completeSpace_iff.mp inferInstance

/-- Continuous embedding `ClampedStrainSpace →L[ℝ] SobolevH1Vec Ω`. -/
def clampedStrainToH1L (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →L[ℝ] SobolevH1Vec Ω :=
  (mixedDirichletSubmodule hd hΩ ΓD).subtypeL.comp
    (clampedStrainEquiv hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).toContinuousLinearMap

@[simp]
theorem clampedStrainToH1L_apply
    (u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedStrainToH1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos u = (u.val : SobolevH1Vec Ω) := by
  rfl

/-- Clamped elasticity operator `A : V →L[ℝ] StrongDual ℝ V` induced by `elasticityBilin` on
`ClampedStrainSpace`. -/
def clampedElasticityOp (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →L[ℝ]
      StrongDual ℝ (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  (elasticityBilin hℱ).bilinearComp
    (clampedStrainToH1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos)
    (clampedStrainToH1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos)

/-- Exact evaluation formula `⟨clampedElasticityOp u, v⟩ = elasticityBilin hℱ u.val v.val`. -/
@[simp]
theorem clampedElasticityOp_apply
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ)
    (u v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ u v =
      elasticityBilin hℱ (u.val : SobolevH1Vec Ω) (v.val : SobolevH1Vec Ω) := by
  rfl

/-- Symmetry of `clampedElasticityOp`: `⟨A u, v⟩ = ⟨A v, u⟩`. -/
theorem clampedElasticityOp_symm
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ)
    (u v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ u v =
      clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ v u :=
  elasticityBilin_symm hℱ (u.val : SobolevH1Vec Ω) (v.val : SobolevH1Vec Ω)

/-- **Exact strong monotonicity of `clampedElasticityOp` with constant `m_ℱ`** on
`ClampedStrainSpace`. -/
theorem clampedElasticityOp_stronglyMonotone
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ)
    (u v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    m_ℱ * ‖u - v‖ ^ 2 ≤
      (clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ u -
        clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ v) (u - v) := by
  rw [← map_sub (clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ) u v,
    clampedElasticityOp_apply, norm_clampedStrainSpace]
  exact elasticityBilin_coercive_strain hℱ ((u - v).val : SobolevH1Vec Ω)

/-- Coercivity (`IsCoercive`) of `clampedElasticityOp` on `ClampedStrainSpace`. -/
theorem isCoercive_clampedElasticityOp
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) :
    IsCoercive (B := (clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ :
      ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →L[ℝ]
        ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →L[ℝ] ℝ)) :=
  ⟨m_ℱ, hℱ.1, fun u ↦ by
    have h := clampedElasticityOp_stronglyMonotone
      (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (hΓD_meas := hΓD_meas) (hΓD_sub := hΓD_sub) (hΓD_pos := hΓD_pos) hℱ u 0
    simpa [sq, mul_assoc] using h⟩

end InstancesAndEquiv

end ClampedStrainSpace

/-! ### Section 3: Clamped Traces, Bilateral Contact Subspace `V₁`, and Load Functional -/

section ContactTracesAndBilateralSpace

section BilateralAndLoad

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {ΓD ΓC ΓT : Set (EuclideanSpace ℝ (Fin d))}
  (hΓD_meas : MeasurableSet ΓD)
  (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)

/-- Scalar normal boundary trace on `ClampedStrainSpace`: `V →L[ℝ] L²(Γ_C)`. -/
def clampedNormalTraceL
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (normalTraceL hd hΩ hν_meas hν_le).comp
    (clampedStrainToH1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos)

@[simp]
theorem clampedNormalTraceL_apply
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedNormalTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le v =
      normalTraceL hd hΩ hν_meas hν_le (v.val : SobolevH1Vec Ω) := by
  rfl

/-- `Fin 1`-valued normal boundary trace on `ClampedStrainSpace`: `V →L[ℝ] L²(Γ_C; ℝ¹)`. -/
def clampedNormalTraceFin1L
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 1)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (normalTraceFin1L hd hΩ hν_meas hν_le).comp
    (clampedStrainToH1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos)

@[simp]
theorem clampedNormalTraceFin1L_apply
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedNormalTraceFin1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le v =
      normalTraceFin1L hd hΩ hν_meas hν_le (v.val : SobolevH1Vec Ω) := by
  rfl

/-- Tangential boundary trace on `ClampedStrainSpace`: `V →L[ℝ] L²(Γ_C; ℝ^d)`. -/
def clampedTangentialTraceL
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (tangentialTraceL hd hΩ hν_meas hν_le).comp
    (clampedStrainToH1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos)

/-- Evaluation formula for `clampedTangentialTraceL`. -/
theorem clampedTangentialTraceL_apply
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    clampedTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le v =
      tangentialTraceL hd hΩ hν_meas hν_le (v.val : SobolevH1Vec Ω) := by
  rfl

/-- **Compactness of `clampedNormalTraceL`**. -/
theorem isCompactOperator_clampedNormalTraceL
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsCompactOperator (clampedNormalTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :=
  (isCompactOperator_normalTraceL hd hΩ hν_meas hν_le).comp_clm _

/-- **Compactness of `clampedNormalTraceFin1L`**. -/
theorem isCompactOperator_clampedNormalTraceFin1L
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsCompactOperator
      (clampedNormalTraceFin1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :=
  (isCompactOperator_normalTraceFin1L hd hΩ hν_meas hν_le).comp_clm _

/-- **Compactness of `clampedTangentialTraceL`**. -/
theorem isCompactOperator_clampedTangentialTraceL
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsCompactOperator
      (clampedTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :=
  (isCompactOperator_tangentialTraceL hd hΩ hν_meas hν_le).comp_clm _

/-- Bilateral contact subspace `V₁ = {v ∈ V : v_ν = 0 a.e. on Γ_C}` defined as the kernel of
`clampedNormalTraceL` inside `ClampedStrainSpace`. -/
def bilateralSubmodule
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    Submodule ℝ (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  LinearMap.ker
    (clampedNormalTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).toLinearMap

/-- Type-level bilateral contact Hilbert space `V₁ = {v ∈ V : v_ν = 0 on Γ_C}`. -/
abbrev BilateralStrainSpace
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :=
  bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le

@[simp]
theorem mem_bilateralSubmodule_iff
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    v ∈ bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le ↔
      normalTraceL hd hΩ hν_meas hν_le (v.val : SobolevH1Vec Ω) = 0 :=
  Iff.rfl

/-- Norm-closedness of `bilateralSubmodule` in `ClampedStrainSpace`. -/
theorem isClosed_bilateralSubmodule
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsClosed (bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le :
      Set (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos)) :=
  (clampedNormalTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).isClosed_ker

/-- **Completeness of `BilateralStrainSpace`**: as a closed subspace of `ClampedStrainSpace`, `V₁`
is a complete real Hilbert space under the symmetric strain inner product. -/
instance instCompleteSpaceBilateralStrainSpace
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    CompleteSpace (BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :=
  (isClosed_bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).completeSpace_coe

/-- Restricted elasticity operator `A : V₁ →L[ℝ] StrongDual ℝ V₁` on `BilateralStrainSpace`. -/
def bilateralElasticityOp
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) :
    BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le →L[ℝ]
      StrongDual ℝ (BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :=
  (clampedElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hℱ).bilinearComp
    (bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).subtypeL
    (bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).subtypeL

@[simp]
theorem bilateralElasticityOp_apply
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ)
    (u v : BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :
    bilateralElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le hℱ u v =
      elasticityBilin hℱ ((u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val :
        SobolevH1Vec Ω)
        ((v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val : SobolevH1Vec Ω) := by
  rfl

/-- Symmetry of `bilateralElasticityOp` on `BilateralStrainSpace`. -/
theorem bilateralElasticityOp_symm
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ)
    (u v : BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :
    bilateralElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le hℱ u v =
      bilateralElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le hℱ v u := by
  rw [bilateralElasticityOp_apply, bilateralElasticityOp_apply]
  exact elasticityBilin_symm hℱ _ _

/-- **Exact strong monotonicity of `bilateralElasticityOp` with constant `m_ℱ`** on `V₁`. -/
theorem bilateralElasticityOp_stronglyMonotone
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ)
    (u v : BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :
    m_ℱ * ‖u - v‖ ^ 2 ≤
      (bilateralElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le hℱ u -
        bilateralElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le hℱ v)
        (u - v) := by
  let u₀ : SobolevH1Vec Ω :=
    ((u : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val : SobolevH1Vec Ω)
  let v₀ : SobolevH1Vec Ω :=
    ((v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val : SobolevH1Vec Ω)
  have h1 :
      (bilateralElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le hℱ u -
        bilateralElasticityOp hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le hℱ v) (u - v) =
      elasticityBilin hℱ (u₀ - v₀) (u₀ - v₀) := by
    change elasticityBilin hℱ u₀ (u₀ - v₀) - elasticityBilin hℱ v₀ (u₀ - v₀) =
      elasticityBilin hℱ (u₀ - v₀) (u₀ - v₀)
    rw [map_sub (elasticityBilin hℱ) u₀ v₀, sub_apply]
  have h2 : ‖u - v‖ = ‖sobolevSymmStrainL (u₀ - v₀)‖ := rfl
  rw [h1, h2]
  exact elasticityBilin_coercive_strain hℱ (u₀ - v₀)

/-- Restricted tangential boundary trace `γ_{j_τ} : V₁ →L[ℝ] L²(Γ_C; ℝ^d)` on
`BilateralStrainSpace`. -/
def bilateralTangentialTraceL
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (clampedTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).comp
    (bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).subtypeL

/-- On `BilateralStrainSpace`, where `v_ν = 0` on `Γ_C`, `bilateralTangentialTraceL v` equals the
full vector trace `contactVecTraceL v`! -/
theorem bilateralTangentialTraceL_eq_contactVecTraceL
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (v : BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :
    bilateralTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le v =
      contactVecTraceL hd hΩ ΓC
        ((v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val : SobolevH1Vec Ω) := by
  let uH1 : SobolevH1Vec Ω :=
    ((v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val : SobolevH1Vec Ω)
  have hv0 : normalTraceL hd hΩ hν_meas hν_le uH1 = 0 := v.property
  apply Lp.ext
  filter_upwards [tangentialTraceL_ae_eq hd hΩ hν_meas hν_le uH1,
    (normalTraceL_ae_eq hd hΩ hν_meas hν_le uH1).symm.trans
      (hv0 ▸ Lp.coeFn_zero ℝ 2 _)] with x htau hn0
  change tangentialTraceL hd hΩ hν_meas hν_le uH1 x = contactVecTraceL hd hΩ ΓC uH1 x
  rw [htau, hn0, Pi.zero_apply, zero_smul, sub_zero]

/-- **Compactness of `bilateralTangentialTraceL`** on `BilateralStrainSpace`. -/
theorem isCompactOperator_bilateralTangentialTraceL
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsCompactOperator
      (bilateralTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :=
  (isCompactOperator_clampedTangentialTraceL hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
    hν_meas hν_le).comp_clm _

/-- Vector-valued `L²(Ω; ℝ^d)` value embedding `H¹(Ω; ℝ^d) →L[ℝ] L²(Ω; ℝ^d)`. -/
def sobolevH1VecEuclidValueL :
    SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (piLpEuclidLpEquiv
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp (sobolevH1VecValueL (Ω := Ω))

/-- Evaluation formula for `sobolevH1VecEuclidValueL`. -/
theorem sobolevH1VecEuclidValueL_apply (u : SobolevH1Vec Ω) :
    sobolevH1VecEuclidValueL u =
      piLpEuclidLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL u) := by
  rfl

/-- Body-force + surface-traction load functional `f ∈ V*` on `ClampedStrainSpace`:
`⟨f, v⟩ = ∫_Ω ⟪f₀(x), v(x)⟫ dx + ∫_{Γ_T} ⟪f₂(x), γ_{Γ_T} v(x)⟫ ds`. -/
def contactLoadFunctional
    (f₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓT)) :
    StrongDual ℝ (ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :=
  ((innerSL ℝ f₀).comp (sobolevH1VecEuclidValueL (Ω := Ω)) +
    (innerSL ℝ f₂).comp (contactVecTraceL hd hΩ ΓT)).comp
    (clampedStrainToH1L hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos)

/-- Integral characterization of `contactLoadFunctional`:
`contactLoadFunctional f₀ f₂ v = ∫_Ω ⟪f₀ x, v x⟫ dx + ∫_{Γ_T} ⟪f₂ x, γ_{Γ_T} v x⟫ ds`. -/
theorem contactLoadFunctional_apply
    (f₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓT))
    (v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos) :
    contactLoadFunctional hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos f₀ f₂ v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪f₀ x, sobolevH1VecEuclidValueL (v.val : SobolevH1Vec Ω) x⟫_ℝ) +
      ∫ x, ⟪f₂ x, contactVecTraceL hd hΩ ΓT (v.val : SobolevH1Vec Ω) x⟫_ℝ
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓT) := by
  simp only [contactLoadFunctional, ContinuousLinearMap.comp_apply, add_apply,
    innerSL_apply_apply, clampedStrainToH1L_apply, L2.inner_def]

/-- Restriction of `contactLoadFunctional` to the bilateral contact subspace `V₁`. -/
def bilateralLoadFunctional
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (f₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓT)) :
    StrongDual ℝ (BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :=
  (contactLoadFunctional hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos f₀ f₂).comp
    (bilateralSubmodule hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le).subtypeL

/-- Integral characterization of `bilateralLoadFunctional`:
`bilateralLoadFunctional f₀ f₂ v = ∫_Ω ⟪f₀ x, v x⟫ dx + ∫_{Γ_T} ⟪f₂ x, γ_{Γ_T} v x⟫ ds`. -/
theorem bilateralLoadFunctional_apply
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (f₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓT))
    (v : BilateralStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le) :
    bilateralLoadFunctional hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hν_meas hν_le f₀ f₂ v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪f₀ x, sobolevH1VecEuclidValueL
          ((v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val : SobolevH1Vec Ω)
          x⟫_ℝ) +
      ∫ x, ⟪f₂ x, contactVecTraceL hd hΩ ΓT
        ((v : ClampedStrainSpace hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos).val : SobolevH1Vec Ω) x⟫_ℝ
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓT) := by
  simp only [bilateralLoadFunctional, contactLoadFunctional, ContinuousLinearMap.comp_apply,
    add_apply, innerSL_apply_apply, clampedStrainToH1L_apply, L2.inner_def,
    Submodule.subtypeL_apply]

/-- For any elasticity tensor `ℱ` and `u ∈ H¹(Ω; ℝ^d)`, each pointwise strain-energy product
`x ↦ ℱ x i j k l * ε_{kl}(u)(x) * ε_{ij}(u)(x)` is Lebesgue integrable on `Ω`. -/
theorem integrable_elasticity_strain_entry
    {ℱ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ} {m_ℱ : ℝ}
    (hℱ : IsElasticityTensor Ω ℱ m_ℱ) (u v : SobolevH1Vec Ω) (i j k l : Fin d) :
    Integrable (fun x ↦
        ℱ x i j k l * sobolevSymmStrainL u k l x * sobolevSymmStrainL v i j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  integrable_weighted_prod (memLp_top_elasticity_entry hℱ i j k l)
    (sobolevSymmStrainL u k l) (sobolevSymmStrainL v i j)

/-- For any body force `f₀ ∈ L²(Ω; ℝ^d)` and `u ∈ H¹(Ω; ℝ^d)`, the pointwise inner product
`x ↦ ⟪f₀ x, sobolevH1VecEuclidValueL u x⟫_ℝ` is Lebesgue integrable on `Ω`. -/
theorem integrable_inner_sobolevH1VecEuclidValueL
    (f₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : SobolevH1Vec Ω) :
    Integrable (fun x ↦ ⟪f₀ x, sobolevH1VecEuclidValueL u x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  L2.integrable_inner f₀ (sobolevH1VecEuclidValueL u)

end BilateralAndLoad

end ContactTracesAndBilateralSpace

end PaperLib.Variational.Hemivariational

end
