/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.PDE.Caccioppoli.Basic
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness

/-!
# Operator-Valued Divergence-Form Elliptic Equations, Caccioppoli Estimates, and Compactness

This module develops the $H^1$ and $H^1_{\mathrm{loc}}$ weak solution theory for homogeneous
second-order divergence-form elliptic equations $-\mathrm{div}(A \nabla u) = 0$ on open subsets
$\Omega \subseteq \mathbb{R}^n$ whose coefficient field
$A : \mathbb{R}^n \to (\mathbb{R}^n \toL[\mathbb{R}] \mathbb{R}^n)$ takes values in continuous
linear operators on Euclidean space and satisfies almost-everywhere uniform ellipticity and
operator-norm bounds.

Bridging operator-valued coefficients to `TauCeti.PDE.UniformlyEllipticOn` via almost-everywhere
clamping and `Matrix.toEuclideanCLM.symm`, we prove the interior Caccioppoli inequality with
smooth compactly supported cutoffs, deduce the interior $W^{1,2}(U)$ bound in terms of the
ambient $L^2(\Omega)$ norm on any relatively compact open subset $U \Subset \Omega$, and
establish both weak-to-strong local $W^{1,2}$ sequential compactness for bounded sequences of
$W^{1,2}(\Omega)$ solutions and local $W^{1,2}_{\mathrm{loc}}$ sequential compactness under
uniform local $L^2$ bounds.

## Main declarations

* `EllipticPDE.IsUniformlyEllipticLinCoeff`, `EllipticPDE.isUniformlyEllipticLinCoeff_def`,
  `EllipticPDE.isUniformlyEllipticLinCoeff_iff`, `EllipticPDE.IsUniformlyEllipticLinCoeff.mono`:
  almost-everywhere uniform coercivity and operator-norm boundedness on an open set.
* `EllipticPDE.IsWeakDivEllipticSol`, `EllipticPDE.isWeakDivEllipticSol_def`,
  `EllipticPDE.isWeakDivEllipticSol_iff`, `EllipticPDE.IsWeakDivEllipticSol.restrictL`,
  `EllipticPDE.IsWeakDivEllipticSol.zero`, `EllipticPDE.IsWeakDivEllipticSol.add`,
  `EllipticPDE.IsWeakDivEllipticSol.smul`, `EllipticPDE.IsWeakDivEllipticSol.neg`,
  `EllipticPDE.IsWeakDivEllipticSol.sub`: global $W^{1,2}(\Omega)$ weak divergence solutions and
  closure under restriction and vector-space operations.
* `EllipticPDE.IsWeakDivEllipticSolLoc`, `EllipticPDE.isWeakDivEllipticSolLoc_def`,
  `EllipticPDE.isWeakDivEllipticSolLoc_iff`,
  `EllipticPDE.IsWeakDivEllipticSol.isWeakDivEllipticSolLoc`:
  local $W^{1,2}_{\mathrm{loc}}(\Omega)$ weak divergence solutions.
* `EllipticPDE.caccioppoli_cutoff_of_isWeakDivEllipticSol`: interior Caccioppoli gradient estimate
  for weak divergence solutions with operator coefficients.
* `EllipticPDE.norm_w1p_le_norm_value_of_isWeakDivEllipticSol`: interior $W^{1,2}(U)$ control by
  $\|u\|_{L^2(\Omega)}$ for relatively compact $U \Subset \Omega$.
* `EllipticPDE.exists_subseq_tendsto_of_isWeakDivEllipticSol_bounded`: weak $W^{1,2}(\Omega)$ and
  strong local $W^{1,2}(U)$ compactness of bounded sequences of weak divergence solutions.
* `EllipticPDE.exists_subseq_tendsto_of_isWeakDivEllipticSolLoc`: local $W^{1,2}(U)$ compactness
  for $W^{1,2}_{\mathrm{loc}}(\Omega)$ solutions under uniform local $L^2$ bounds.

## References

* Erik Duse, *A generalized Montel theorem for a class of first order elliptic equations with
  measurable coefficients*, arXiv:2011.12185 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace EllipticPDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Matrix NNReal Topology

/-! ### Operator-Field Uniform Ellipticity and Weak Divergence Solutions -/

section Definitions

variable {n : ℕ}

/-- Uniform ellipticity and essential operator-norm boundedness of a linear-operator coefficient
field `A : ℝⁿ → (ℝⁿ →L[ℝ] ℝⁿ)` on an open set `Ω`: `0 < lam ≤ Lam` and almost everywhere on `Ω`,
`lam ‖v‖² ≤ ⟪A x v, v⟫` for all `v` and `‖A x‖ ≤ Lam`. -/
def IsUniformlyEllipticLinCoeff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ ≤ Lam

/-- Definitional unfolding of `IsUniformlyEllipticLinCoeff`. -/
theorem isUniformlyEllipticLinCoeff_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} :
    IsUniformlyEllipticLinCoeff Ω A lam Lam =
      (0 < lam ∧ lam ≤ Lam ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧
            ‖A x‖ ≤ Lam) := by
  rfl

/-- Logical equivalence unfolding `IsUniformlyEllipticLinCoeff`. -/
@[simp, grind =]
theorem isUniformlyEllipticLinCoeff_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} :
    IsUniformlyEllipticLinCoeff Ω A lam Lam ↔
      0 < lam ∧ lam ≤ Lam ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ ≤ Lam := by
  exact Iff.rfl

/-- Restricting to a smaller open domain preserves uniform ellipticity of `A`. -/
theorem IsUniformlyEllipticLinCoeff.mono {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam) (hU : U ≤ Ω) :
    IsUniformlyEllipticLinCoeff U A lam Lam := by
  refine ⟨hA.1, hA.2.1, hA.2.2.filter_mono ?_⟩
  exact ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU))

/-- Global $W^{1,2}(\Omega)$ weak solution predicate for `-div(A ∇u) = 0`: for every test function
`φ ∈ 𝓓(Ω, ℝ)`, `∫_Ω ⟪A x (∇u x), ∇φ x⟫ = 0`. -/
def IsWeakDivEllipticSol (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (u : TauCeti.W1p volume Ω 2) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ),
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪A x (TauCeti.W1p.gradient u x), gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0

/-- Definitional unfolding of `IsWeakDivEllipticSol`. -/
theorem isWeakDivEllipticSol_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.W1p volume Ω 2} :
    IsWeakDivEllipticSol Ω A u =
      (∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪A x (TauCeti.W1p.gradient u x),
            gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0) := by
  rfl

/-- Logical equivalence unfolding `IsWeakDivEllipticSol`. -/
@[simp, grind =]
theorem isWeakDivEllipticSol_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.W1p volume Ω 2} :
    IsWeakDivEllipticSol Ω A u ↔
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪A x (TauCeti.W1p.gradient u x),
            gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  exact Iff.rfl

/-- Restricting a global weak divergence solution to a smaller open set yields a weak divergence
solution there. -/
theorem IsWeakDivEllipticSol.restrictL {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.W1p volume Ω 2} (hu : IsWeakDivEllipticSol Ω A u) (hU : U ≤ Ω) :
    IsWeakDivEllipticSol U A (TauCeti.W1p.restrictL hU u) := by
  intro ψ
  let φ : 𝓓(Ω, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hzero : ∀ x ∉ (U : Set (EuclideanSpace ℝ (Fin n))),
      ⟪A x (TauCeti.W1p.gradient u x),
        gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := fun x hx ↦ by
    have hxsupp : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := fun h ↦
      hx (ψ.tsupport_subset h)
    rw [show (φ : EuclideanSpace ℝ (Fin n) → ℝ) = ψ from rfl,
      TauCeti.gradient_of_notMem_tsupport hxsupp, inner_zero_right]
  have hind : (U : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun x ↦ ⟪A x (TauCeti.W1p.gradient u x),
        gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun x ↦ ⟪A x (TauCeti.W1p.gradient u x),
          gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
    ext x
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
    · rw [Set.indicator_of_mem hxU, Set.indicator_of_mem (hU hxU)]
    · rw [Set.indicator_of_notMem hxU]
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxΩ, hzero x hxU]
      · rw [Set.indicator_of_notMem hxΩ]
  calc
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ⟪A x (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU u) x),
          gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ
      = ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          ⟪A x (TauCeti.W1p.gradient u x),
            gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [TauCeti.W1p.gradient_restrictL_ae hU u] with x hx
          rw [hx]
          rfl
    _ = ∫ x, (U : Set (EuclideanSpace ℝ (Fin n))).indicator
          (fun y ↦ ⟪A y (TauCeti.W1p.gradient u y),
            gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) y⟫_ℝ) x :=
          (integral_indicator U.isOpen.measurableSet).symm
    _ = ∫ x, (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (fun y ↦ ⟪A y (TauCeti.W1p.gradient u y),
            gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) y⟫_ℝ) x := by
          rw [hind]
    _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪A x (TauCeti.W1p.gradient u x),
            gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
          integral_indicator Ω.isOpen.measurableSet
    _ = 0 := hu φ

/-- The zero Sobolev function is a weak divergence solution. -/
theorem IsWeakDivEllipticSol.zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} :
    IsWeakDivEllipticSol Ω A 0 := by
  intro φ
  have hgrad : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := map_zero _
  have hae : (fun x ↦ ⟪A x (TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) x),
      gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    rw [hgrad, hx, Pi.zero_apply, map_zero, inner_zero_left]
  rw [integral_congr_ae hae, integral_zero]

/-- Scalar multiples of weak divergence solutions are weak divergence solutions. -/
theorem IsWeakDivEllipticSol.smul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.W1p volume Ω 2} (hu : IsWeakDivEllipticSol Ω A u) (c : ℝ) :
    IsWeakDivEllipticSol Ω A (c • u) := by
  intro φ
  have hgrad : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := map_smul _ c u
  have hae : (fun x ↦ ⟪A x (TauCeti.W1p.gradient (c • u) x),
      gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ c * ⟪A x (TauCeti.W1p.gradient u x),
        gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u)] with x hx
    rw [hgrad, hx, Pi.smul_apply, map_smul, real_inner_smul_left]
  rw [integral_congr_ae hae, integral_const_mul, hu φ, mul_zero]

/-- Negations of weak divergence solutions are weak divergence solutions. -/
theorem IsWeakDivEllipticSol.neg {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.W1p volume Ω 2} (hu : IsWeakDivEllipticSol Ω A u) :
    IsWeakDivEllipticSol Ω A (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

/-- Local $W^{1,2}_{\mathrm{loc}}(\Omega)$ weak solution predicate for `-div(A ∇u) = 0`: on every
relatively compact open subset `U ⋐ Ω`, `u` agrees almost everywhere with a global $W^{1,2}(U)$
weak divergence solution `u_U`. -/
def IsWeakDivEllipticSolLoc (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
    closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ u_U : TauCeti.W1p volume U 2,
      (TauCeti.W1p.value u_U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U] u ∧
      IsWeakDivEllipticSol U A u_U

/-- Definitional unfolding of `IsWeakDivEllipticSolLoc`. -/
theorem isWeakDivEllipticSolLoc_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeakDivEllipticSolLoc Ω A u =
      (∀ U : Opens (EuclideanSpace ℝ (Fin n)),
        closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) →
        ∃ u_U : TauCeti.W1p volume U 2,
          (TauCeti.W1p.value u_U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U] u ∧
          IsWeakDivEllipticSol U A u_U) := by
  rfl

/-- Logical equivalence unfolding `IsWeakDivEllipticSolLoc`. -/
@[simp, grind =]
theorem isWeakDivEllipticSolLoc_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeakDivEllipticSolLoc Ω A u ↔
      ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
        closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) →
        ∃ u_U : TauCeti.W1p volume U 2,
          (TauCeti.W1p.value u_U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U] u ∧
          IsWeakDivEllipticSol U A u_U := by
  exact Iff.rfl

/-- Every global $W^{1,2}(\Omega)$ weak divergence solution is a local weak divergence solution on
`Ω`. -/
theorem IsWeakDivEllipticSol.isWeakDivEllipticSolLoc {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.W1p volume Ω 2} (hu : IsWeakDivEllipticSol Ω A u) :
    IsWeakDivEllipticSolLoc Ω A (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) := by
  intro U hU _
  have hU' : U ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hU)
  exact ⟨TauCeti.W1p.restrictL hU' u, TauCeti.W1p.value_restrictL_ae hU' u, hu.restrictL hU'⟩

end Definitions

/-! ### Bridge to `TauCeti.PDE.UniformlyEllipticOn` and Unconditional Caccioppoli Inequality -/

section Caccioppoli

variable {n : ℕ}

private noncomputable def linCoeffToMatrix
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm T

private lemma dotProduct_linCoeffToMatrix_mulVec
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (η ξ : EuclideanSpace ℝ (Fin n)) :
    dotProduct η (Matrix.mulVec (linCoeffToMatrix T) ξ) = ⟪T ξ, η⟫_ℝ := by
  rw [← Matrix.inner_toEuclideanCLM, linCoeffToMatrix, StarAlgEquiv.apply_symm_apply,
    real_inner_comm]

private lemma matrixBilinearForm_linCoeffToMatrix
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (η ξ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.matrixBilinearForm (linCoeffToMatrix T) η ξ = ⟪T ξ, η⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, dotProduct_linCoeffToMatrix_mulVec]

private noncomputable def clampedMatrixField
    (A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (lam Lam : ℝ) : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun x ↦
    if (∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ) ∧ ‖A x‖ ≤ Lam
    then linCoeffToMatrix (A x)
    else lam • (1 : Matrix (Fin n) (Fin n) ℝ)

private lemma clampedMatrixField_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam) :
    clampedMatrixField A lam Lam =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ linCoeffToMatrix (A x) := by
  classical
  filter_upwards [hA.2.2] with x hx
  simp only [clampedMatrixField, ite_eq_left_iff]
  exact fun hnot ↦ (hnot hx).elim

private lemma aestronglyMeasurable_clampedMatrixField {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    AEStronglyMeasurable (clampedMatrixField A lam Lam)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ linCoeffToMatrix (A x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    Matrix.continuous_toEuclideanCLM_symm.comp_aestronglyMeasurable hAm
  exact hmeas.congr (clampedMatrixField_ae_eq hA).symm

private lemma uniformlyEllipticOn_clampedMatrixField {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam) :
    TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (clampedMatrixField A lam Lam) lam Lam := by
  classical
  refine TauCeti.PDE.UniformlyEllipticOn.of_bounds hA.1 hA.2.1 (fun {x} _ ξ ↦ ?_)
    (fun {x} _ η ξ ↦ ?_)
  · dsimp only [clampedMatrixField]
    split_ifs with hx
    · rw [Matrix.toQuadraticForm'_apply, dotProduct_linCoeffToMatrix_mulVec]
      exact hx.1 ξ
    · rw [TauCeti.PDE.toQuadraticForm'_smul_one]
  · dsimp only [clampedMatrixField]
    split_ifs with hx
    · rw [dotProduct_linCoeffToMatrix_mulVec, real_inner_comm]
      calc
        |⟪η, A x ξ⟫_ℝ| ≤ ‖η‖ * ‖A x ξ‖ := abs_real_inner_le_norm η (A x ξ)
        _ ≤ ‖η‖ * (‖A x‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (A x) ξ) (norm_nonneg η)
        _ ≤ ‖η‖ * (Lam * ‖ξ‖) := by gcongr; exact hx.2
        _ = Lam * ‖η‖ * ‖ξ‖ := by ring
    · exact TauCeti.PDE.abs_dotProduct_smul_one_mulVec_le_of_abs_le
        ((abs_of_pos hA.1).trans_le hA.2.1) η ξ

private lemma memLp_energyIntegrand_clampedMatrixField {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (clampedMatrixField A lam Lam x)
      ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
      ((0 : EuclideanSpace ℝ (Fin n) → ℝ) x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hEll := uniformlyEllipticOn_clampedMatrixField hA
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hEll.upper_nonneg
    (aestronglyMeasurable_clampedMatrixField hA hAm)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hEll.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma energyFormH1_clampedMatrixField_ofTestFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (u : TauCeti.W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    TauCeti.PDE.energyFormH1 (clampedMatrixField A lam Lam) 0 0 u
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪A x (TauCeti.W1p.gradient u x), gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [clampedMatrixField_ae_eq hA,
    TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hax hgx
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hax, hgx, matrixBilinearForm_linCoeffToMatrix]

private lemma energyFormH1_clampedMatrixField_eq_zero_of_isWeakDivEllipticSol
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u : TauCeti.W1p volume Ω 2} (hu : IsWeakDivEllipticSol Ω A u)
    (v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 (clampedMatrixField A lam Lam) 0 0 u
      (v : TauCeti.W1p volume Ω 2) = 0 := by
  have hcoeff := memLp_energyIntegrand_clampedMatrixField hA hAm
  have hset : {w : TauCeti.W1p volume Ω 2 |
      TauCeti.PDE.energyFormH1 (clampedMatrixField A lam Lam) 0 0 u w = 0} =
      (TauCeti.PDE.energyFormH1L hcoeff u) ⁻¹' {0} := by
    ext w
    simp [TauCeti.PDE.energyFormH1L_apply]
  have hclosed : IsClosed
      {w : TauCeti.W1p volume Ω 2 |
        TauCeti.PDE.energyFormH1 (clampedMatrixField A lam Lam) 0 0 u w = 0} := by
    rw [hset]
    exact isClosed_singleton.preimage (TauCeti.PDE.energyFormH1L hcoeff u).continuous
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) v.property
  rw [Set.mem_ofPred_eq, energyFormH1_clampedMatrixField_ofTestFunction hA u φ]
  exact hu φ

private lemma isWeakDivEllipticSol_iff_energyFormH1_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    {u : TauCeti.W1p volume Ω 2} :
    IsWeakDivEllipticSol Ω A u ↔
      ∀ φ : 𝓓(Ω, ℝ),
        TauCeti.PDE.energyFormH1 (clampedMatrixField A lam Lam) 0 0 u
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
  simp_rw [isWeakDivEllipticSol_iff, energyFormH1_clampedMatrixField_ofTestFunction hA u]

/-- Sums of weak divergence solutions with uniformly elliptic measurable coefficients are weak
divergence solutions. -/
theorem IsWeakDivEllipticSol.add {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u v : TauCeti.W1p volume Ω 2}
    (hu : IsWeakDivEllipticSol Ω A u) (hv : IsWeakDivEllipticSol Ω A v) :
    IsWeakDivEllipticSol Ω A (u + v) := by
  have hcoeff := memLp_energyIntegrand_clampedMatrixField hA hAm
  rw [isWeakDivEllipticSol_iff_energyFormH1_eq_zero hA] at hu hv ⊢
  intro φ
  rw [← TauCeti.PDE.energyFormH1L_apply hcoeff, map_add, add_apply,
    TauCeti.PDE.energyFormH1L_apply, TauCeti.PDE.energyFormH1L_apply, hu φ, hv φ, add_zero]

/-- Differences of weak divergence solutions with uniformly elliptic measurable coefficients are
weak divergence solutions. -/
theorem IsWeakDivEllipticSol.sub {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u v : TauCeti.W1p volume Ω 2}
    (hu : IsWeakDivEllipticSol Ω A u) (hv : IsWeakDivEllipticSol Ω A v) :
    IsWeakDivEllipticSol Ω A (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hA hAm hv.neg

/-- **Unconditional interior Caccioppoli inequality for operator-valued divergence-form elliptic
equations**: for every `W^{1,2}(Ω)` weak solution of `-div(A ∇u) = 0` with measurable uniformly
elliptic coefficients `lam I ≤ A ≤ Lam` a.e. on `Ω` and every smooth compactly supported cutoff
`ψ ∈ C_c^∞(Ω)`,
`∫_Ω ψ² ‖∇u‖² ≤ (2 Lam / lam)² ∫_Ω ‖∇ψ‖² u²`. -/
theorem caccioppoli_cutoff_of_isWeakDivEllipticSol
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u : TauCeti.W1p volume Ω 2} (hu : IsWeakDivEllipticSol Ω A u)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
      (2 * Lam / lam) ^ 2 *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖gradient ψ x‖ ^ 2 * TauCeti.W1p.value u x ^ 2 := by
  have hEll := uniformlyEllipticOn_clampedMatrixField hA
  have haEff := aestronglyMeasurable_clampedMatrixField hA hAm
  have hv0 : ∀ v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (clampedMatrixField A lam Lam) 0 0 u
        (v : TauCeti.W1p volume Ω 2) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := fun v ↦ by
    rw [energyFormH1_clampedMatrixField_eq_zero_of_isWeakDivEllipticSol hA hAm hu v]
    symm
    have hae : (fun x ↦
        (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  have hcacc := hEll.setIntegral_sq_mul_norm_gradient_sq_le haEff hv0 hψ hcpt hts
  have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ψ x ^ 2 * (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
        TauCeti.W1p.value u x = 0 := by
    have hae : (fun x ↦ ψ x ^ 2 *
        (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x *
          TauCeti.W1p.value u x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
      rw [hx, Pi.zero_apply, mul_zero, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  rw [hrhs, mul_zero, add_zero] at hcacc
  exact hcacc

/-- **Interior `W^{1,2}` estimate in terms of the `L²` norm**: for every relatively compact open
subset `U ⋐ Ω`, there exists `C > 0` (independent of `u`) such that every global `W^{1,2}(Ω)`
weak divergence solution `u` satisfies `‖u|_U‖_{W^{1,2}(U)} ≤ C ‖u‖_{L²(Ω)}`. -/
theorem norm_w1p_le_norm_value_of_isWeakDivEllipticSol
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ u : TauCeti.W1p volume Ω 2, IsWeakDivEllipticSol Ω A u →
      ‖TauCeti.W1p.restrictL (subset_closure.trans hUΩ) u‖ ≤ C * ‖TauCeti.W1p.value u‖ := by
  obtain ⟨ψ, M, hψ, _, hψ_one, hcpt, hts, hM0, hψM, hgradM⟩ :=
    hUc.exists_contDiff_cutoff_with_bounds Ω.isOpen hUΩ
  refine ⟨Real.sqrt (1 + ((2 * Lam / lam) * M) ^ 2),
    Real.sqrt_pos.mpr (by positivity), fun u hu ↦ ?_⟩
  let hUle : U ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hUΩ)
  let uU := TauCeti.W1p.restrictL hUle u
  have hval_int : Integrable (fun x ↦ TauCeti.W1p.value u x ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
  have hval_le : ‖TauCeti.W1p.value uU‖ ^ 2 ≤ ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq uU,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u]
    have hcongr : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value uU x ^ 2 =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value u x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_restrictL_ae hUle u] with x hx
      rw [hx]
    rw [hcongr]
    exact setIntegral_mono_set hval_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (subset_closure.trans hUΩ))
  have hgrad_int_U : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ‖TauCeti.W1p.gradient uU x‖ ^ 2 =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ψ x ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
      TauCeti.W1p.gradient_restrictL_ae hUle u] with x hxU hgx
    have hx1 : ψ x = 1 := interior_subset (hψ_one (subset_closure hxU))
    rw [hgx, hx1, one_pow, one_mul]
  have hψgrad_int : Integrable (fun x ↦ ψ x ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hng := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
    refine (hng.const_mul (M ^ 2)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (hψ.continuous.pow 2).aestronglyMeasurable.mul hng.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hsq : ψ x ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hψM x) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hgrad_le : ‖TauCeti.W1p.gradient uU‖ ^ 2 ≤
      ((2 * Lam / lam) * M) ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq uU, hgrad_int_U]
    calc
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ψ x ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ψ x ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
          setIntegral_mono_set hψgrad_int (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall (subset_closure.trans hUΩ))
      _ ≤ (2 * Lam / lam) ^ 2 *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖gradient ψ x‖ ^ 2 * TauCeti.W1p.value u x ^ 2 :=
          caccioppoli_cutoff_of_isWeakDivEllipticSol hA hAm hu hψ hcpt hts
      _ ≤ (2 * Lam / lam) ^ 2 *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), M ^ 2 * TauCeti.W1p.value u x ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono ?_ (hval_int.const_mul (M ^ 2)) fun x ↦ ?_) (sq_nonneg _)
          · refine (hval_int.const_mul (M ^ 2)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
            · have hcont : Continuous (fun y ↦ ‖gradient ψ y‖ ^ 2) :=
                ((hψ.gradient_right (m := 1) (by simp)).continuous.norm).pow 2
              exact hcont.aestronglyMeasurable.mul hval_int.aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hgradM x) 2) (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hgradM x) 2) (sq_nonneg _)
      _ = ((2 * Lam / lam) * M) ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2 := by
          rw [integral_const_mul, TauCeti.W1p.integral_value_sq_eq_norm_value_sq u]
          ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq uU, mul_pow,
    Real.sq_sqrt (by positivity)]
  nlinarith

end Caccioppoli

/-! ### Weak and Strong Local `W^{1,2}` Compactness -/

section Compactness

variable {n : ℕ}

private lemma exists_between_compact_closure_open
    {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ W : Opens (EuclideanSpace ℝ (Fin n)),
      closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
      closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hUc.exists_cthickening_subset_open Ω.isOpen hUΩ
  refine ⟨⟨Metric.thickening (δ / 2) (closure (U : Set (EuclideanSpace ℝ (Fin n)))),
    Metric.isOpen_thickening⟩, Metric.self_subset_thickening (half_pos hδ) _, ?_, ?_⟩
  · exact hUc.cthickening.of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  · exact (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_mono (half_le_self hδ.le) _).trans hδΩ)

private lemma tendsto_of_isCompactOperator_of_tendsto_toWeakSpace
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SeparatingDual ℝ F]
    {K : E →L[ℝ] F} (hK : IsCompactOperator K) {x : ℕ → E} {x₀ : E} {B : ℝ}
    (hx_bd : ∀ k, ‖x k‖ ≤ B)
    (hx_weak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) Filter.atTop
      (𝓝 (toWeakSpace ℝ E x₀))) :
    Filter.Tendsto (fun k ↦ K (x k)) Filter.atTop (𝓝 (K x₀)) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_dist⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
  obtain ⟨y, ρ, hρ_mono, hρ_lim⟩ := hK.exists_subseq_tendsto (fun m ↦ hx_bd (ψ m))
  have h1 : Filter.Tendsto (fun m ↦ toWeakSpace ℝ F (K (x (ψ (ρ m))))) Filter.atTop
      (𝓝 (toWeakSpace ℝ F y)) :=
    (toWeakSpaceCLM ℝ F).continuous.tendsto y |>.comp hρ_lim
  have h2 : Filter.Tendsto (fun m ↦ toWeakSpace ℝ F (K (x (ψ (ρ m))))) Filter.atTop
      (𝓝 (toWeakSpace ℝ F (K x₀))) :=
    (WeakSpace.map K).continuous.tendsto (toWeakSpace ℝ E x₀) |>.comp
      (hx_weak.comp (hψ_mono.comp hρ_mono).tendsto_atTop)
  have hy : y = K x₀ := (toWeakSpace ℝ F).injective (tendsto_nhds_unique h1 h2)
  rw [hy, Metric.tendsto_atTop] at hρ_lim
  obtain ⟨M, hM⟩ := hρ_lim ε hε
  exact (hM M le_rfl).not_ge (hψ_dist (ρ M))

/-- **Weak-to-strong local `W^{1,2}` compactness for bounded sequences of weak divergence
solutions**: every bounded sequence of `W^{1,2}(Ω)` solutions of `-div(A ∇uⱼ) = 0` has a
subsequence converging weakly in `W^{1,2}(Ω)` to a weak divergence solution `u_lim`, and
strongly in `W^{1,2}(U)` on every relatively compact open subset `U ⋐ Ω`. -/
theorem exists_subseq_tendsto_of_isWeakDivEllipticSol_bounded
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u : ℕ → TauCeti.W1p volume Ω 2} (hu : ∀ j, IsWeakDivEllipticSol Ω A (u j))
    (hbd : ∃ B : ℝ, ∀ j, ‖u j‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (u_lim : TauCeti.W1p volume Ω 2),
      StrictMono φ ∧ IsWeakDivEllipticSol Ω A u_lim ∧
        Filter.Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Ω 2) (u (φ k)))
          Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) u_lim)) ∧
        ∀ (U : Opens (EuclideanSpace ℝ (Fin n))),
          IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) →
          ∀ hU : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
            (Ω : Set (EuclideanSpace ℝ (Fin n))),
            Filter.Tendsto
              (fun k ↦ TauCeti.W1p.restrictL (subset_closure.trans hU) (u (φ k)))
              Filter.atTop
              (𝓝 (TauCeti.W1p.restrictL (subset_closure.trans hU) u_lim)) := by
  obtain ⟨B, hB⟩ := hbd
  have hrange_bd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨B, by rintro _ ⟨j, rfl⟩; exact hB j⟩
  obtain ⟨u_lim, φ, hφ, hweak⟩ := TauCeti.W1p.exists_subseq_tendsto_toWeakSpace
    (mu := volume) (Omega := Ω) (p := 2) (by norm_num) (by simp) hrange_bd
  have hcoeff := memLp_energyIntegrand_clampedMatrixField hA hAm
  have hu_lim : IsWeakDivEllipticSol Ω A u_lim := by
    rw [isWeakDivEllipticSol_iff_energyFormH1_eq_zero hA]
    intro ψ
    let Lψ : StrongDual ℝ (TauCeti.W1p volume Ω 2) :=
      (TauCeti.PDE.energyFormH1L hcoeff).flip (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ)
    have hLcont : Continuous (fun z : WeakSpace ℝ (TauCeti.W1p volume Ω 2) ↦
        WeakSpace.pairing ℝ (TauCeti.W1p volume Ω 2) z Lψ) :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (TauCeti.W1p volume Ω 2)) Lψ
    have hLtend : Filter.Tendsto (fun k ↦ Lψ (u (φ k))) Filter.atTop (𝓝 (Lψ u_lim)) := by
      simpa only [Function.comp_def, WeakSpace.pairing_apply_toWeakSpace_apply] using
        (hLcont.tendsto (toWeakSpace ℝ (TauCeti.W1p volume Ω 2) u_lim)).comp hweak
    have hLzero : ∀ k, Lψ (u (φ k)) = 0 := fun k ↦ by
      change TauCeti.PDE.energyFormH1L hcoeff (u (φ k))
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) = 0
      rw [TauCeti.PDE.energyFormH1L_apply]
      exact (isWeakDivEllipticSol_iff_energyFormH1_eq_zero hA).mp (hu (φ k)) ψ
    simp_rw [hLzero] at hLtend
    have hlim0 : Lψ u_lim = 0 := tendsto_nhds_unique hLtend tendsto_const_nhds
    simpa only [Lψ, ContinuousLinearMap.flip_apply, TauCeti.PDE.energyFormH1L_apply] using hlim0
  refine ⟨φ, u_lim, hφ, hu_lim, hweak, fun U hUc hU ↦ ?_⟩
  obtain ⟨W, hUW, hWc, hWΩ⟩ := exists_between_compact_closure_open hUc hU
  have hWΩ' : W ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
  let K : TauCeti.W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (TauCeti.W1p.value (mu := volume) (Omega := W) (p := 2)).comp (TauCeti.W1p.restrictL hWΩ')
  have hK : IsCompactOperator K := TauCeti.W1p.isCompactOperator_value_restrictL hWc hWΩ
  have hval_tend : Filter.Tendsto (fun k ↦ K (u (φ k))) Filter.atTop (𝓝 (K u_lim)) :=
    tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hK (fun k ↦ hB (φ k)) hweak
  have hA_W : IsUniformlyEllipticLinCoeff W A lam Lam := hA.mono hWΩ'
  have hAm_W : AEStronglyMeasurable A (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    hAm.mono_measure (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hWΩ'))
  obtain ⟨C, _, hC⟩ := norm_w1p_le_norm_value_of_isWeakDivEllipticSol hA_W hAm_W hUc hUW
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrr (v : TauCeti.W1p volume Ω 2) :
      TauCeti.W1p.restrictL (subset_closure.trans hUW) (TauCeti.W1p.restrictL hWΩ' v) =
        TauCeti.W1p.restrictL (subset_closure.trans hU) v := by
    apply TauCeti.W1p.restrictL_eq_of_value_ae_eq
    have hmU := ae_mono (Measure.restrict_mono_set volume (subset_closure.trans hUW))
    exact ((TauCeti.W1p.value_restrictL_ae hWΩ' v).filter_mono hmU).trans
      (TauCeti.W1p.value_restrictL_ae (subset_closure.trans hU) v).symm
  have hbound : ∀ k,
      ‖TauCeti.W1p.restrictL (subset_closure.trans hU) (u (φ k)) -
          TauCeti.W1p.restrictL (subset_closure.trans hU) u_lim‖ ≤
        C * ‖K (u (φ k)) - K u_lim‖ := fun k ↦ by
    let wk := TauCeti.W1p.restrictL hWΩ' (u (φ k)) - TauCeti.W1p.restrictL hWΩ' u_lim
    have hwk : IsWeakDivEllipticSol W A wk :=
      ((hu (φ k)).restrictL hWΩ').sub hA_W hAm_W (hu_lim.restrictL hWΩ')
    have hrestr : TauCeti.W1p.restrictL (subset_closure.trans hUW) wk =
        TauCeti.W1p.restrictL (subset_closure.trans hU) (u (φ k)) -
          TauCeti.W1p.restrictL (subset_closure.trans hU) u_lim :=
      (map_sub (TauCeti.W1p.restrictL (subset_closure.trans hUW))
        (TauCeti.W1p.restrictL hWΩ' (u (φ k))) (TauCeti.W1p.restrictL hWΩ' u_lim)).trans
        (congrArg₂ HSub.hSub (hrr (u (φ k))) (hrr u_lim))
    have hvalwk : TauCeti.W1p.value wk = K (u (φ k)) - K u_lim :=
      map_sub (TauCeti.W1p.value (mu := volume) (Omega := W) (p := 2))
        (TauCeti.W1p.restrictL hWΩ' (u (φ k))) (TauCeti.W1p.restrictL hWΩ' u_lim)
    have hCwk := hC wk hwk
    rw [hrestr, hvalwk] at hCwk
    exact hCwk
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := C)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hval_tend)

/-- **Local `W^{1,2}` compactness for `W^{1,2}_{\mathrm{loc}}(Ω)` weak divergence solutions**:
given a sequence of local solutions `(uⱼ)` uniformly bounded in `L²(V)` on every relatively
compact `V ⋐ Ω`, on each `U ⋐ Ω` there exist a subsequence `φ` and a weak divergence solution
`u_U ∈ W^{1,2}(U)` such that any sequence of `W^{1,2}(U)` representatives of `uⱼ` converges
strongly in `W^{1,2}(U)` along `φ` to `u_U`. -/
theorem exists_subseq_tendsto_of_isWeakDivEllipticSolLoc
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} (hA : IsUniformlyEllipticLinCoeff Ω A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ j, IsWeakDivEllipticSolLoc Ω A (u j))
    (hL2 : ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
      IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
      closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ B : ℝ, ∀ j (u_V : TauCeti.W1p volume V 2),
        (TauCeti.W1p.value u_V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V] u j →
        ‖TauCeti.W1p.value u_V‖ ≤ B)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (φ : ℕ → ℕ) (u_U : TauCeti.W1p volume U 2),
      StrictMono φ ∧ IsWeakDivEllipticSol U A u_U ∧
        ∀ w : ℕ → TauCeti.W1p volume U 2,
          (∀ j, (TauCeti.W1p.value (w j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
            u j) →
          Filter.Tendsto (fun k ↦ w (φ k)) Filter.atTop (𝓝 u_U) := by
  obtain ⟨V, hUV, hVc, hVΩ⟩ := exists_between_compact_closure_open hUc hUΩ
  obtain ⟨W, hVW, hWc, hWΩ⟩ := exists_between_compact_closure_open hVc hVΩ
  let hUV' : U ≤ V := SetLike.coe_subset_coe.mp (subset_closure.trans hUV)
  let hVW' : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW)
  let hWΩ' : W ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
  let hVΩ' : V ≤ Ω := hVW'.trans hWΩ'
  choose w_W hw_W_ae hw_W_sol using fun j ↦ hu j W hWΩ hWc
  obtain ⟨B₀, hB₀⟩ := hL2 W hWc hWΩ
  have hA_W : IsUniformlyEllipticLinCoeff W A lam Lam := hA.mono hWΩ'
  have hAm_W : AEStronglyMeasurable A (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    hAm.mono_measure (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hWΩ'))
  obtain ⟨C, hCpos, hC⟩ := norm_w1p_le_norm_value_of_isWeakDivEllipticSol hA_W hAm_W hVc hVW
  let v : ℕ → TauCeti.W1p volume V 2 := fun j ↦ TauCeti.W1p.restrictL hVW' (w_W j)
  have hv_sol : ∀ j, IsWeakDivEllipticSol V A (v j) := fun j ↦ (hw_W_sol j).restrictL hVW'
  have hv_bd : ∀ j, ‖v j‖ ≤ C * B₀ := fun j ↦
    (hC (w_W j) (hw_W_sol j)).trans
      (mul_le_mul_of_nonneg_left (hB₀ j (w_W j) (hw_W_ae j)) hCpos.le)
  have hA_V : IsUniformlyEllipticLinCoeff V A lam Lam := hA.mono hVΩ'
  have hAm_V : AEStronglyMeasurable A (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    hAm.mono_measure (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hVΩ'))
  obtain ⟨φ, v_lim, hφ, hv_lim_sol, -, hv_tend⟩ :=
    exists_subseq_tendsto_of_isWeakDivEllipticSol_bounded hA_V hAm_V hv_sol ⟨C * B₀, hv_bd⟩
  refine ⟨φ, TauCeti.W1p.restrictL hUV' v_lim, hφ, hv_lim_sol.restrictL hUV', fun w hw ↦ ?_⟩
  have hw_eq : ∀ j, w j = TauCeti.W1p.restrictL hUV' (v j) := fun j ↦ by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    have hV_sub : volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))) ≤
        volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) :=
      Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr (hUV'.trans hVW'))
    have hvj_ae : (TauCeti.W1p.value (TauCeti.W1p.restrictL hUV' (v j)) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U] u j := by
      have h1 := TauCeti.W1p.value_restrictL_ae hUV' (v j)
      have h2 := (TauCeti.W1p.value_restrictL_ae hVW' (w_W j)).filter_mono
        (ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hUV')))
      exact h1.trans (h2.trans ((hw_W_ae j).filter_mono (ae_mono hV_sub)))
    exact (hw j).trans hvj_ae.symm
  simpa only [hw_eq] using hv_tend U hUc hUV

end Compactness

end EllipticPDE
