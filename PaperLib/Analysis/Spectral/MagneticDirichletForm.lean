/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Two-Dimensional Magnetic Dirichlet Form and Friedrichs Laplacian

This module develops the two-dimensional magnetic Dirichlet quadratic form, the Friedrichs
self-adjoint magnetic Dirichlet Laplacian, and the closed magnetic Sobolev form domain on open
subsets of `ℝ²` under a constant perpendicular magnetic field `B ∈ ℝ` in the symmetric linear gauge
`A_B(x₀, x₁) = (-(B/2) x₁, (B/2) x₀)`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `MagneticDirichlet.vecPotentialCLM`, `MagneticDirichlet.vecPotential`: symmetric linear-gauge
  vector potential `A_B(x)`, orthogonality `⟪A_B(x), x⟫_ℝ = 0`, skew-symmetry, and Euclidean norm
  `‖A_B(x)‖ = (|B|/2) ‖x‖`.
* `MagneticDirichlet.IsTestFunOn`, `MagneticDirichlet.partialDeriv`, `MagneticDirichlet.magGrad`,
  `MagneticDirichlet.magLaplaceSmooth`, `MagneticDirichlet.integral_inner_magLaplaceSmooth_eq`:
  test-function core, magnetic momentum, classical magnetic Laplacian, and integration by parts.
* `MagneticDirichlet.coreDomain`, `MagneticDirichlet.coreLaplacian`,
  `MagneticDirichlet.magneticLaplacian`, `MagneticDirichlet.isSelfAdjoint_magneticLaplacian`,
  `MagneticDirichlet.hasLowerBound_magneticLaplacian`: densely defined nonnegative symmetric core
  operator and its Friedrichs self-adjoint extension.
* `MagneticDirichlet.FormDomain`, `MagneticDirichlet.valueCLM`, `MagneticDirichlet.magGradCLM`,
  `MagneticDirichlet.sesqEnergyForm`, `MagneticDirichlet.energyForm`, `MagneticDirichlet.energy`,
  `MagneticDirichlet.valueCLM_injective`, `MagneticDirichlet.denseRange_valueCLM`: magnetic Sobolev
  form domain, bounded sesquilinear energy form, closability, and dense range in `L²(Ω; ℂ)`.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace MagneticDirichlet

/-! ### Section 1: Symmetric Linear-Gauge Vector Potential -/

/-- Continuous linear map for the symmetric linear-gauge vector potential on `ℝ²`. -/
def vecPotentialCLM (B : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -(B / 2) • ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)) +
    (B / 2) • ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1))

/-- Symmetric linear-gauge magnetic vector potential `A_B(x₀, x₁) = (-(B / 2) x₁, (B / 2) x₀)`. -/
def vecPotential (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vecPotentialCLM B x

theorem vecPotential_def (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecPotential B x = vecPotentialCLM B x := by unfold vecPotential; rfl

@[simp, grind =]
theorem vecPotential_apply_zero (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecPotential B x 0 = -(B / 2) * x 1 := by simp [vecPotential, vecPotentialCLM]

@[simp, grind =]
theorem vecPotential_apply_one (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecPotential B x 1 = (B / 2) * x 0 := by simp [vecPotential, vecPotentialCLM]

@[simp, grind =]
theorem vecPotential_zero_left (x : EuclideanSpace ℝ (Fin 2)) : vecPotential 0 x = 0 := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem vecPotential_zero_right (B : ℝ) : vecPotential B 0 = 0 := (vecPotentialCLM B).map_zero

theorem vecPotential_add (B : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    vecPotential B (x + y) = vecPotential B x + vecPotential B y := (vecPotentialCLM B).map_add x y

theorem vecPotential_sub (B : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    vecPotential B (x - y) = vecPotential B x - vecPotential B y := (vecPotentialCLM B).map_sub x y

theorem vecPotential_smul (B c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecPotential B (c • x) = c • vecPotential B x := (vecPotentialCLM B).map_smul c x

theorem vecPotential_neg_field (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecPotential (-B) x = -vecPotential B x := by ext i; fin_cases i <;> simp <;> ring

/-- Smoothness of the linear-gauge vector potential. -/
theorem contDiff_vecPotential (B : ℝ) : ContDiff ℝ ∞ (vecPotential B) :=
  (vecPotentialCLM B).contDiff

/-- Pointwise orthogonality `⟪A_B(x), x⟫_ℝ = 0` in the symmetric gauge. -/
@[simp, grind =]
theorem inner_vecPotential_self (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪vecPotential B x, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, vecPotential_apply_zero, vecPotential_apply_one]
  ring

/-- Skew-symmetry `⟪A_B(x), y⟫_ℝ = -⟪x, A_B(y)⟫_ℝ` of the linear-gauge vector potential. -/
theorem inner_vecPotential_skew (B : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪vecPotential B x, y⟫_ℝ = -⟪x, vecPotential B y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, vecPotential_apply_zero, vecPotential_apply_one]
  ring

/-- Exact Euclidean norm `‖A_B(x)‖ = (|B| / 2) * ‖x‖` in the symmetric gauge. -/
theorem norm_vecPotential (B : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖vecPotential B x‖ = |B| / 2 * ‖x‖ := by
  have hsq : ‖vecPotential B x‖ ^ 2 = (|B| / 2 * ‖x‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, vecPotential_apply_zero, vecPotential_apply_one, div_pow]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### Section 2: Smooth Test Functions, Magnetic Gradient & Integration by Parts -/

/-- Predicate expressing that `φ : ℝ² → ℂ` is smooth with compact topological support in `Ω`. -/
def IsTestFunOn (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))

@[simp, grind =]
theorem isTestFunOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsTestFunOn Ω φ ↔
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  unfold IsTestFunOn; rfl

theorem IsTestFunOn.zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : IsTestFunOn Ω 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

theorem IsTestFunOn.add {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) (hψ : IsTestFunOn Ω ψ) :
    IsTestFunOn Ω (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

theorem IsTestFunOn.neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) : IsTestFunOn Ω (-φ) :=
  ⟨hφ.1.neg, hφ.2.1.neg, by simpa [tsupport_neg] using hφ.2.2⟩

theorem IsTestFunOn.sub {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) (hψ : IsTestFunOn Ω ψ) :
    IsTestFunOn Ω (φ - ψ) := by simpa [sub_eq_add_neg] using hφ.add hψ.neg

theorem IsTestFunOn.const_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (c : ℂ) (hφ : IsTestFunOn Ω φ) :
    IsTestFunOn Ω (c • φ) :=
  ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) φ).trans hφ.2.2⟩

theorem IsTestFunOn.star {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    IsTestFunOn Ω (fun x ↦ starRingEnd ℂ (φ x)) :=
  ⟨Complex.conjCLE.contDiff.comp hφ.1, hφ.2.1.comp_left (map_zero _),
    by simpa [tsupport, Function.support] using hφ.2.2⟩

theorem IsTestFunOn.mono {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω' φ) : IsTestFunOn Ω φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩

theorem IsTestFunOn.eq_zero_of_notMem {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hφ.2.2 hts)

theorem IsTestFunOn.memLp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) (p : ℝ≥0∞) :
    MemLp φ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).mono_measure Measure.restrict_le_self

/-- Coordinate partial derivative `∂_j φ (x)` along the `j`-th standard basis vector of `ℝ²`. -/
def partialDeriv (j : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

theorem partialDeriv_def (j : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv j φ x = fderiv ℝ φ x (EuclideanSpace.single j 1) := by unfold partialDeriv; rfl

private theorem contDiff_partialDeriv (j : Fin 2) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (partialDeriv j φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem tsupport_partialDeriv_subset (j : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    tsupport (partialDeriv j φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hx ↦ by
    by_contra hnot
    exact mem_support.mp hx
      (by simp [partialDeriv, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]))
    (isClosed_tsupport φ)

private theorem hasCompactSupport_partialDeriv (j : Fin 2) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hc : HasCompactSupport φ) : HasCompactSupport (partialDeriv j φ) :=
  HasCompactSupport.of_support_subset_isCompact hc
    ((subset_tsupport _).trans (tsupport_partialDeriv_subset j φ))

/-- Pointwise magnetic momentum `(-i ∇ + A_B) φ (x) ∈ ℂ²`. -/
def magGrad (B : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ -Complex.I * partialDeriv j φ x + (vecPotential B x j : ℂ) * φ x

theorem magGrad_def (B : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magGrad B φ x = WithLp.toLp 2 fun j : Fin 2 ↦
      -Complex.I * partialDeriv j φ x + (vecPotential B x j : ℂ) * φ x := by unfold magGrad; rfl

@[simp, grind =]
theorem magGrad_apply (B : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    magGrad B φ x j = -Complex.I * partialDeriv j φ x + (vecPotential B x j : ℂ) * φ x := by
  unfold magGrad; rfl

private theorem contDiff_vecPotential_coord (B : ℝ) (j : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (vecPotential B x j : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).comp
      (contDiff_vecPotential B))

private theorem contDiff_magGrad_coord (B : ℝ) (j : Fin 2) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (fun x ↦ magGrad B φ x j) :=
  (contDiff_const.mul (contDiff_partialDeriv j hφ)).add ((contDiff_vecPotential_coord B j).mul hφ)

private theorem contDiff_magGrad (B : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (magGrad B φ) := by
  have heq : magGrad B φ = fun x ↦
      magGrad B φ x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        magGrad B φ x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    funext x; ext j; fin_cases j <;> simp
  rw [heq]
  exact ((contDiff_magGrad_coord B 0 hφ).smul contDiff_const).add
    ((contDiff_magGrad_coord B 1 hφ).smul contDiff_const)

private theorem tsupport_magGrad_subset (B : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    tsupport (magGrad B φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hx ↦ by
    by_contra hnot
    refine mem_support.mp hx ?_
    ext j
    simp [magGrad_apply, partialDeriv, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq,
      image_eq_zero_of_notMem_tsupport hnot]) (isClosed_tsupport φ)

private theorem hasCompactSupport_magGrad (B : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hc : HasCompactSupport φ) : HasCompactSupport (magGrad B φ) :=
  HasCompactSupport.of_support_subset_isCompact hc
    ((subset_tsupport _).trans (tsupport_magGrad_subset B φ))

theorem IsTestFunOn.memLp_magGrad {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) (p : ℝ≥0∞) :
    MemLp (magGrad B φ) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ((contDiff_magGrad B hφ.1).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_magGrad B hφ.2.1)).mono_measure Measure.restrict_le_self

theorem IsTestFunOn.magGrad_coord {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ) (j : Fin 2)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    IsTestFunOn Ω (fun x ↦ magGrad B φ x j) := by
  have hts : tsupport (fun x ↦ magGrad B φ x j) ⊆ tsupport (magGrad B φ) :=
    closure_minimal (fun _ hx ↦ subset_tsupport _ (mem_support.mpr fun h0 ↦
      mem_support.mp hx (by simp [h0]))) (isClosed_tsupport _)
  exact ⟨contDiff_magGrad_coord B j hφ.1,
    HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_magGrad B hφ.2.1)
      ((subset_tsupport _).trans hts),
    hts.trans ((tsupport_magGrad_subset B φ).trans hφ.2.2)⟩

/-- Classical pointwise magnetic Laplacian `(-i ∇ + A_B)² φ (x)` on `ℝ²`. -/
def magLaplaceSmooth (B : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ j : Fin 2, magGrad B (fun y ↦ magGrad B φ y j) x j

theorem magLaplaceSmooth_def (B : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    magLaplaceSmooth B φ x = ∑ j : Fin 2, magGrad B (fun y ↦ magGrad B φ y j) x j := by
  unfold magLaplaceSmooth; rfl

/-- Expanded coordinate form `(-Δ - 2 i A_B · ∇ + ‖A_B‖²) φ` of the classical magnetic Laplacian. -/
theorem magLaplaceSmooth_eq_expanded (B : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin 2)) :
    magLaplaceSmooth B φ x =
      -(∑ j : Fin 2, partialDeriv j (partialDeriv j φ) x) -
        2 * Complex.I * (∑ j : Fin 2, (vecPotential B x j : ℂ) * partialDeriv j φ x) +
        ((‖vecPotential B x‖ ^ 2 : ℝ) : ℂ) * φ x := by
  have hterm : ∀ j : Fin 2, partialDeriv j (fun y ↦ magGrad B φ y j) x =
      -Complex.I * partialDeriv j (partialDeriv j φ) x +
        (vecPotential B x j : ℂ) * partialDeriv j φ x := fun j ↦ by
    have hd1 : HasFDerivAt (partialDeriv j φ) (fderiv ℝ (partialDeriv j φ) x) x :=
      (((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
        contDiff_const).differentiable one_ne_zero x).hasFDerivAt
    have hdA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (vecPotential B y j : ℂ))
        (Complex.ofRealCLM.comp ((EuclideanSpace.proj j).comp (vecPotentialCLM B))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        (((EuclideanSpace.proj j).comp (vecPotentialCLM B)).hasFDerivAt)
    have hdφ := ((hφ.of_le one_le_two).differentiable one_ne_zero x).hasFDerivAt
    have hcomb := (hd1.const_mul (-Complex.I)).add (hdA.mul hdφ)
    have h0 : (vecPotentialCLM B (EuclideanSpace.single j 1)) j = 0 := by
      fin_cases j <;> simp [vecPotentialCLM]
    have hfun : (fun y ↦ magGrad B φ y j) =
        (fun y ↦ -Complex.I * partialDeriv j φ y) +
          (fun y ↦ (vecPotential B y j : ℂ)) * φ := rfl
    rw [partialDeriv_def, hfun, hcomb.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      PiLp.proj_apply, h0, Complex.ofRealCLM_apply, Complex.ofReal_zero]
    rw [← partialDeriv_def, ← partialDeriv_def]
    ring
  have hm0 : magGrad B (fun y ↦ magGrad B φ y 0) x 0 =
      -Complex.I * (-Complex.I * partialDeriv 0 (partialDeriv 0 φ) x +
        (vecPotential B x 0 : ℂ) * partialDeriv 0 φ x) +
        (vecPotential B x 0 : ℂ) * (-Complex.I * partialDeriv 0 φ x +
          (vecPotential B x 0 : ℂ) * φ x) := by
    rw [magGrad_apply, hterm 0, magGrad_apply]
  have hm1 : magGrad B (fun y ↦ magGrad B φ y 1) x 1 =
      -Complex.I * (-Complex.I * partialDeriv 1 (partialDeriv 1 φ) x +
        (vecPotential B x 1 : ℂ) * partialDeriv 1 φ x) +
        (vecPotential B x 1 : ℂ) * (-Complex.I * partialDeriv 1 φ x +
          (vecPotential B x 1 : ℂ) * φ x) := by
    rw [magGrad_apply, hterm 1, magGrad_apply]
  rw [magLaplaceSmooth_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hm0, hm1,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (partialDeriv 0 (partialDeriv 0 φ) x +
    partialDeriv 1 (partialDeriv 1 φ) x) * hI

theorem IsTestFunOn.magLaplace {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    IsTestFunOn Ω (magLaplaceSmooth B φ) := by
  have heq : magLaplaceSmooth B φ =
      (fun x ↦ magGrad B (fun y ↦ magGrad B φ y 0) x 0) +
        (fun x ↦ magGrad B (fun y ↦ magGrad B φ y 1) x 1) := by
    funext x; simp [magLaplaceSmooth_def, Fin.sum_univ_two]
  rw [heq]
  exact ((hφ.magGrad_coord B 0).magGrad_coord B 0).add ((hφ.magGrad_coord B 1).magGrad_coord B 1)

private theorem integral_inner_magGrad_coord_eq (B : ℝ) (j : Fin 2)
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ⟪magGrad B u x j, v x⟫_ℂ =
      ∫ x : EuclideanSpace ℝ (Fin 2), ⟪u x, magGrad B v x j⟫_ℂ := by
  let su : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ starRingEnd ℂ (u x)
  have hsu : ContDiff ℝ ∞ su := Complex.conjCLE.contDiff.comp hu
  have hd_su : ∀ x, fderiv ℝ su x (EuclideanSpace.single j 1) =
      starRingEnd ℂ (partialDeriv j u x) := fun x ↦ by
    have hd : HasFDerivAt su (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x ((hu.differentiable (by simp) x).hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, partialDeriv_def]
  have hint_suv : Integrable (fun x ↦ su x * v x) :=
    (hsu.mul hv).continuous.integrable_of_hasCompactSupport hvc.mul_left
  have hint_dsu_v : Integrable (fun x ↦ fderiv ℝ su x (EuclideanSpace.single j 1) * v x) := by
    simp_rw [hd_su]
    exact ((Complex.conjCLE.contDiff.comp (contDiff_partialDeriv j hu)).mul
      hv).continuous.integrable_of_hasCompactSupport hvc.mul_left
  have hint_su_dv : Integrable (fun x ↦ su x * fderiv ℝ v x (EuclideanSpace.single j 1)) :=
    (hsu.mul (contDiff_partialDeriv j hv)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv j hvc).mul_left
  have hint_A : Integrable (fun x ↦ su x * ((vecPotential B x j : ℂ) * v x)) :=
    (hsu.mul ((contDiff_vecPotential_coord B j).mul hv)).continuous.integrable_of_hasCompactSupport
      (hvc.mul_left.mul_left)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hint_dsu_v hint_su_dv hint_suv
    (fun x _ ↦ hsu.differentiable (by simp) x) (fun x _ ↦ hv.differentiable (by simp) x)
  simp_rw [hd_su, ← partialDeriv_def] at hibp hint_dsu_v hint_su_dv
  have hL : (fun x ↦ ⟪magGrad B u x j, v x⟫_ℂ) =
      fun x ↦ Complex.I * (starRingEnd ℂ (partialDeriv j u x) * v x) +
        su x * ((vecPotential B x j : ℂ) * v x) := by
    funext x
    simp only [su, magGrad_apply, RCLike.inner_apply, map_add, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg]
    ring
  have hR : (fun x ↦ ⟪u x, magGrad B v x j⟫_ℂ) =
      fun x ↦ -Complex.I * (su x * partialDeriv j v x) +
        su x * ((vecPotential B x j : ℂ) * v x) := by
    funext x; simp only [su, magGrad_apply, RCLike.inner_apply]; ring
  rw [hL, hR, integral_add (hint_dsu_v.const_mul _) hint_A,
    integral_add (hint_su_dv.const_mul _) hint_A, integral_const_mul, integral_const_mul, hibp]
  ring

/-- Integration by parts for the classical magnetic Laplacian on smooth test functions. -/
theorem integral_inner_magLaplaceSmooth_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) (hψ : IsTestFunOn Ω ψ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪magLaplaceSmooth B φ x, ψ x⟫_ℂ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪magGrad B φ x, magGrad B ψ x⟫_ℂ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hψ.eq_zero_of_notMem hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : magGrad B ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hψ.2.2 (tsupport_magGrad_subset B ψ hts))
      simp [h0]]
  have hL : (fun x ↦ ⟪magLaplaceSmooth B φ x, ψ x⟫_ℂ) =
      fun x ↦ ⟪magGrad B (fun y ↦ magGrad B φ y 0) x 0, ψ x⟫_ℂ +
        ⟪magGrad B (fun y ↦ magGrad B φ y 1) x 1, ψ x⟫_ℂ := by
    funext x; simp only [magLaplaceSmooth_def, Fin.sum_univ_two, inner_add_left]
  have hR : (fun x ↦ ⟪magGrad B φ x, magGrad B ψ x⟫_ℂ) =
      fun x ↦ ⟪magGrad B φ x 0, magGrad B ψ x 0⟫_ℂ + ⟪magGrad B φ x 1, magGrad B ψ x 1⟫_ℂ := by
    funext x; simp only [PiLp.inner_apply, Fin.sum_univ_two]
  have hiL : ∀ j : Fin 2,
      Integrable (fun x ↦ ⟪magGrad B (fun y ↦ magGrad B φ y j) x j, ψ x⟫_ℂ) := fun j ↦ by
    have hj := (hφ.magGrad_coord B j).magGrad_coord B j
    exact ((hj.star.1.mul hψ.1).continuous.integrable_of_hasCompactSupport
      hψ.2.1.mul_left).congr (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  have hiR : ∀ j : Fin 2,
      Integrable (fun x ↦ ⟪magGrad B φ x j, magGrad B ψ x j⟫_ℂ) := fun j ↦ by
    have hj1 := hφ.magGrad_coord B j
    have hj2 := hψ.magGrad_coord B j
    exact ((hj1.star.1.mul hj2.1).continuous.integrable_of_hasCompactSupport
      hj2.2.1.mul_left).congr
      (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  rw [hL, hR, integral_add (hiL 0) (hiL 1), integral_add (hiR 0) (hiR 1),
    integral_inner_magGrad_coord_eq B 0 (contDiff_magGrad_coord B 0 hφ.1) hψ.1 hψ.2.1,
    integral_inner_magGrad_coord_eq B 1 (contDiff_magGrad_coord B 1 hφ.1) hψ.1 hψ.2.1]

/-- Right-hand integration by parts for the classical magnetic Laplacian on smooth test
functions. -/
theorem integral_inner_magLaplaceSmooth_right {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) (hψ : IsTestFunOn Ω ψ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪φ x, magLaplaceSmooth B ψ x⟫_ℂ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪magGrad B φ x, magGrad B ψ x⟫_ℂ := by
  simpa only [← integral_conj, inner_conj_symm] using
    congrArg (starRingEnd ℂ) (integral_inner_magLaplaceSmooth_eq B hψ hφ)

/-! ### Section 3: Core Operator and Friedrichs Magnetic Dirichlet Laplacian -/

private theorem magGrad_add (B : ℝ) {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    magGrad B (φ + ψ) = magGrad B φ + magGrad B ψ := by
  funext x; ext j
  simp only [magGrad_apply, PiLp.add_apply, Pi.add_apply, partialDeriv,
    fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x), add_apply]
  ring

private theorem magGrad_smul (B : ℝ) (c : ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : magGrad B (c • φ) = c • magGrad B φ := by
  funext x; ext j
  simp only [magGrad_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, partialDeriv,
    fderiv_const_smul (hφ.differentiable (by simp) x), smul_apply]
  ring

private theorem magLaplaceSmooth_add (B : ℝ) {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    magLaplaceSmooth B (φ + ψ) = magLaplaceSmooth B φ + magLaplaceSmooth B ψ := by
  funext x
  simp only [magLaplaceSmooth_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcd : (fun y ↦ magGrad B (φ + ψ) y j) =
      (fun y ↦ magGrad B φ y j) + (fun y ↦ magGrad B ψ y j) := by
    funext y; simp [magGrad_add B hφ hψ]
  rw [hcd]
  simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v j)
    (congrFun (magGrad_add B (contDiff_magGrad_coord B j hφ) (contDiff_magGrad_coord B j hψ)) x)

private theorem magLaplaceSmooth_smul (B : ℝ) (c : ℂ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : magLaplaceSmooth B (c • φ) = c • magLaplaceSmooth B φ := by
  funext x
  simp only [magLaplaceSmooth_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcd : (fun y ↦ magGrad B (c • φ) y j) = c • (fun y ↦ magGrad B φ y j) := by
    funext y; simp [magGrad_smul B c hφ]
  rw [hcd]
  simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v j)
    (congrFun (magGrad_smul B c (contDiff_magGrad_coord B j hφ)) x)

private theorem IsTestFunOn.eq_of_toLp_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ₁ : IsTestFunOn Ω φ₁) (hφ₂ : IsTestFunOn Ω φ₂)
    (heq : (hφ₁.memLp 2).toLp φ₁ = (hφ₂.memLp 2).toLp φ₂) : φ₁ = φ₂ := by
  have hae : φ₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] φ₂ :=
    ((hφ₁.memLp 2).coeFn_toLp).symm.trans (by rw [heq]; exact (hφ₂.memLp 2).coeFn_toLp)
  funext x
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  · by_contra hne
    have hUopen : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | φ₁ y ≠ φ₂ y}) :=
      Ω.isOpen.inter (isOpen_ne_fun hφ₁.1.continuous hφ₂.1.continuous)
    have hae' : ∀ᵐ y ∂volume, y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → φ₁ y = φ₂ y :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp hae
    have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | φ₁ y ≠ φ₂ y} ⊆
        {y | ¬(y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → φ₁ y = φ₂ y)} :=
      fun y hy h ↦ hy.2 (h hy.1)
    exact (hUopen.measure_pos volume ⟨x, hx, hne⟩).ne' (measure_mono_null hsub hae')
  · rw [hφ₁.eq_zero_of_notMem hx, hφ₂.eq_zero_of_notMem hx]

/-- Smooth test-function core submodule in `L²(Ω; ℂ)`. -/
def coreDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) where
  carrier := {f | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ),
    f = (hφ.memLp 2).toLp φ}
  zero_mem' := ⟨0, IsTestFunOn.zero Ω, by simp⟩
  add_mem' := by
    rintro _ _ ⟨φ₁, h₁, rfl⟩ ⟨φ₂, h₂, rfl⟩
    exact ⟨φ₁ + φ₂, h₁.add h₂, ((h₁.memLp 2).toLp_add (h₂.memLp 2)).symm⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    exact ⟨c • φ, hφ.const_smul c, ((hφ.memLp 2).toLp_const_smul c).symm⟩

/-- Density of the smooth test-function core in `L²(Ω; ℂ)`. -/
theorem dense_coreDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Dense (SetLike.coe (coreDomain Ω)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hae0 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ by
      let φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (g x : ℂ)
      have hφ : IsTestFunOn Ω φ := ⟨Complex.ofRealCLM.contDiff.comp hg,
        hgc.comp_left Complex.ofReal_zero, by simpa [φ, tsupport, Function.support] using hgs⟩
      have hinner : ⟪(hφ.memLp 2).toLp φ, f⟫_ℂ = 0 := hf _ ⟨φ, hφ, rfl⟩
      rw [L2.inner_def] at hinner
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _)) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)]]
      exact (integral_congr_ae ((hφ.memLp 2).coeFn_toLp.mono fun x hx ↦ by
        change ⟪(hφ.memLp 2).toLp φ x, f x⟫_ℂ = g x • f x
        rw [hx]; simp [φ, RCLike.inner_apply, Complex.real_smul, mul_comm])).symm.trans hinner
  exact Filter.EventuallyEq.trans
    ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr hae0) (Lp.coeFn_zero ℂ 2 _).symm

private def coreLaplacianFun (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    (x : coreDomain Ω) : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ((x.property.choose_spec.1.magLaplace B).memLp 2).toLp (magLaplaceSmooth B x.property.choose)

private theorem coreLaplacianFun_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (x : coreDomain Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ)
    (hx : (x : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) =
      (hφ.memLp 2).toLp φ) :
    coreLaplacianFun Ω B x = ((hφ.magLaplace B).memLp 2).toLp (magLaplaceSmooth B φ) := by
  have hcx := IsTestFunOn.eq_of_toLp_eq x.property.choose_spec.1 hφ
      (x.property.choose_spec.2.symm.trans hx)
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by rw [hcx])

/-- Classical magnetic Laplacian on the test-function core `C_c^∞(Ω; ℂ) ⊆ L²(Ω; ℂ)`. -/
def coreLaplacian (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) where
  domain := coreDomain Ω
  toFun :=
    { toFun := coreLaplacianFun Ω B
      map_add' := fun x y ↦ by
        obtain ⟨φx, hx, heqx⟩ := x.property
        obtain ⟨φy, hy, heqy⟩ := y.property
        rw [coreLaplacianFun_eq B x hx heqx, coreLaplacianFun_eq B y hy heqy,
          coreLaplacianFun_eq B (x + y) (hx.add hy)
            (by rw [AddSubmonoid.coe_add, heqx, heqy, ← (hx.memLp 2).toLp_add (hy.memLp 2)]),
          ← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _
          (Eventually.of_forall (congrFun (magLaplaceSmooth_add B hx.1 hy.1)))
      map_smul' := fun c x ↦ by
        obtain ⟨φx, hx, heqx⟩ := x.property
        rw [RingHom.id_apply, coreLaplacianFun_eq B x hx heqx,
          coreLaplacianFun_eq B (c • x) (hx.const_smul c)
            (by rw [SetLike.val_smul, heqx, ← (hx.memLp 2).toLp_const_smul c]),
          ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _
          (Eventually.of_forall (congrFun (magLaplaceSmooth_smul B c hx.1))) }

@[simp, grind =]
theorem coreLaplacian_domain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    (coreLaplacian Ω B).domain = coreDomain Ω := by unfold coreLaplacian; rfl

theorem IsTestFunOn.mem_coreLaplacian_domain {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    (hφ.memLp 2).toLp φ ∈ (coreLaplacian Ω B).domain := by
  rw [coreLaplacian_domain]; exact ⟨φ, hφ, rfl⟩

/-- Evaluation of `coreLaplacian` on a smooth test function embedded into `L²(Ω; ℂ)`. -/
theorem coreLaplacian_toLp {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    coreLaplacian Ω B ⟨(hφ.memLp 2).toLp φ, hφ.mem_coreLaplacian_domain B⟩ =
      ((hφ.magLaplace B).memLp 2).toLp (magLaplaceSmooth B φ) := by
  unfold coreLaplacian
  exact coreLaplacianFun_eq B ⟨(hφ.memLp 2).toLp φ, ⟨φ, hφ, rfl⟩⟩ hφ rfl

private theorem inner_toLp_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {f g : EuclideanSpace ℝ (Fin 2) → E}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪f z, g z⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mp (hg.coeFn_toLp.mono fun z hz1 hz2 ↦ by
    dsimp only; rw [hz2, hz1]))

/-- Symmetry (`IsFormalAdjoint`) of the magnetic core Laplacian on `C_c^∞(Ω; ℂ)`. -/
theorem isFormalAdjoint_coreLaplacian (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    (coreLaplacian Ω B).IsFormalAdjoint (coreLaplacian Ω B) := by
  intro x y
  have hxmem : (x : Lp ℂ 2 _) ∈ coreDomain Ω := by rw [← coreLaplacian_domain Ω B]; exact x.property
  have hymem : (y : Lp ℂ 2 _) ∈ coreDomain Ω := by rw [← coreLaplacian_domain Ω B]; exact y.property
  obtain ⟨φ, hφ, hx⟩ := hxmem
  obtain ⟨ψ, hψ, hy⟩ := hymem
  rw [show x = ⟨(hφ.memLp 2).toLp φ, hφ.mem_coreLaplacian_domain B⟩ from Subtype.ext hx,
    show y = ⟨(hψ.memLp 2).toLp ψ, hψ.mem_coreLaplacian_domain B⟩ from Subtype.ext hy,
    coreLaplacian_toLp B hφ, coreLaplacian_toLp B hψ]
  dsimp only
  rw [inner_toLp_eq_setIntegral, inner_toLp_eq_setIntegral,
    integral_inner_magLaplaceSmooth_eq B hφ hψ, integral_inner_magLaplaceSmooth_right B hφ hψ]

/-- Nonnegativity (`HasLowerBound 0`) of the magnetic core Laplacian on `C_c^∞(Ω; ℂ)`. -/
theorem hasLowerBound_coreLaplacian (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    (coreLaplacian Ω B).HasLowerBound 0 := by
  rw [LinearPMap.hasLowerBound_def]
  intro x
  have hxmem : (x : Lp ℂ 2 _) ∈ coreDomain Ω := by rw [← coreLaplacian_domain Ω B]; exact x.property
  obtain ⟨φ, hφ, hx⟩ := hxmem
  rw [show x = ⟨(hφ.memLp 2).toLp φ, hφ.mem_coreLaplacian_domain B⟩ from Subtype.ext hx,
    coreLaplacian_toLp B hφ]
  dsimp only
  rw [zero_mul, inner_toLp_eq_setIntegral, integral_inner_magLaplaceSmooth_right B hφ hφ]
  have hpt : (fun z ↦ ⟪magGrad B φ z, magGrad B φ z⟫_ℂ) =
      fun z ↦ ((‖magGrad B φ z‖ ^ 2 : ℝ) : ℂ) :=
    funext fun z ↦ by simp [inner_self_eq_norm_sq_to_K]
  rw [hpt, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Self-adjoint magnetic Dirichlet Laplacian on `Ω ⊆ ℝ²` via Friedrichs extension. -/
def magneticLaplacian (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (coreLaplacian Ω B).friedrichsExtension
    (isFormalAdjoint_coreLaplacian Ω B) (hasLowerBound_coreLaplacian Ω B)

theorem magneticLaplacian_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    magneticLaplacian Ω B =
      (coreLaplacian Ω B).friedrichsExtension
        (isFormalAdjoint_coreLaplacian Ω B) (hasLowerBound_coreLaplacian Ω B) := by
  unfold magneticLaplacian; rfl

theorem coreLaplacian_le_magneticLaplacian (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    coreLaplacian Ω B ≤ magneticLaplacian Ω B :=
  LinearPMap.le_friedrichsExtension (coreLaplacian Ω B)
    (by rw [coreLaplacian_domain]; exact dense_coreDomain Ω)
    (isFormalAdjoint_coreLaplacian Ω B) (hasLowerBound_coreLaplacian Ω B)

theorem dense_magneticLaplacian_domain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    Dense (SetLike.coe (magneticLaplacian Ω B).domain) :=
  LinearPMap.dense_friedrichsExtension_domain (coreLaplacian Ω B)
    (by rw [coreLaplacian_domain]; exact dense_coreDomain Ω)
    (isFormalAdjoint_coreLaplacian Ω B) (hasLowerBound_coreLaplacian Ω B)

/-- Self-adjointness of the Friedrichs magnetic Dirichlet Laplacian on arbitrary open sets `Ω`. -/
theorem isSelfAdjoint_magneticLaplacian (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    IsSelfAdjoint (magneticLaplacian Ω B) :=
  LinearPMap.isSelfAdjoint_friedrichsExtension (coreLaplacian Ω B)
    (by rw [coreLaplacian_domain]; exact dense_coreDomain Ω)
    (isFormalAdjoint_coreLaplacian Ω B) (hasLowerBound_coreLaplacian Ω B)

/-- Nonnegativity (`HasLowerBound 0`) of the Friedrichs magnetic Dirichlet Laplacian. -/
theorem hasLowerBound_magneticLaplacian (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    (magneticLaplacian Ω B).HasLowerBound 0 :=
  LinearPMap.hasLowerBound_friedrichsExtension (coreLaplacian Ω B)
    (by rw [coreLaplacian_domain]; exact dense_coreDomain Ω)
    (isFormalAdjoint_coreLaplacian Ω B) (hasLowerBound_coreLaplacian Ω B)

/-! ### Section 4: Magnetic Sobolev Form Domain, Energy Form & Closability -/

/-- Ambient `L²` jet Hilbert space `L²(Ω; ℂ) ×₂ L²(Ω; ℂ²)` carrying the graph norm of `magGrad`. -/
abbrev AmbientJet (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : Type :=
  WithLp 2
    (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ×
      Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))

/-- Submodule of smooth compactly supported magnetic jets `(φ, (-i ∇ + A_B) φ)` in
`AmbientJet Ω`. -/
def testJetSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    Submodule ℂ (AmbientJet Ω) where
  carrier := {J | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ),
    J = WithLp.toLp 2 ((hφ.memLp 2).toLp φ, (hφ.memLp_magGrad B 2).toLp (magGrad B φ))}
  zero_mem' := by
    refine ⟨0, IsTestFunOn.zero Ω, ?_⟩
    have h0 : magGrad B 0 = 0 := by funext x; ext j; simp [magGrad_apply, partialDeriv]
    exact (WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [h0]))).symm
  add_mem' := by
    rintro _ _ ⟨φ₁, h₁, rfl⟩ ⟨φ₂, h₂, rfl⟩
    refine ⟨φ₁ + φ₂, h₁.add h₂, (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)).symm⟩
    · simp [← (h₁.memLp 2).toLp_add (h₂.memLp 2)]
    · simp only [WithLp.ofLp_add, Prod.snd_add, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (magGrad_add B h₁.1 h₂.1)))
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    refine ⟨c • φ, hφ.const_smul c, (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)).symm⟩
    · simp [← (hφ.memLp 2).toLp_const_smul c]
    · simp only [WithLp.ofLp_smul, Prod.smul_snd, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (magGrad_smul B c hφ.1)))

/-- Magnetic Dirichlet Sobolev form domain `H¹_{0, B}(Ω)`, defined as the closure of smooth
compactly supported magnetic jets `(φ, (-i ∇ + A_B) φ)` in `AmbientJet Ω`. -/
abbrev FormDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) : Type :=
  (testJetSubmodule Ω B).topologicalClosure

/-- Canonical `L²(Ω; ℂ)` value projection from `FormDomain Ω B`. -/
def valueCLM (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    FormDomain Ω B →L[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (WithLp.fstL 2 ℂ _ _).comp (testJetSubmodule Ω B).topologicalClosure.subtypeL

/-- Canonical `L²(Ω; ℂ²)` weak magnetic gradient projection from `FormDomain Ω B`. -/
def magGradCLM (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    FormDomain Ω B →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (WithLp.sndL 2 ℂ _ _).comp (testJetSubmodule Ω B).topologicalClosure.subtypeL

/-- Embedding of a smooth compactly supported test function `φ` into `FormDomain Ω B`. -/
def ofTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ) : FormDomain Ω B :=
  ⟨WithLp.toLp 2 ((hφ.memLp 2).toLp φ, (hφ.memLp_magGrad B 2).toLp (magGrad B φ)),
    Submodule.le_topologicalClosure (testJetSubmodule Ω B) ⟨φ, hφ, rfl⟩⟩

@[simp, grind =]
theorem valueCLM_ofTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ) :
    valueCLM Ω B (ofTestFun B φ hφ) = (hφ.memLp 2).toLp φ := by unfold valueCLM ofTestFun; rfl

@[simp, grind =]
theorem magGradCLM_ofTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ) :
    magGradCLM Ω B (ofTestFun B φ hφ) = (hφ.memLp_magGrad B 2).toLp (magGrad B φ) := by
  unfold magGradCLM ofTestFun; rfl

/-- Graph inner product identity on `FormDomain Ω B`. -/
theorem inner_formDomain {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u v : FormDomain Ω B) :
    ⟪u, v⟫_ℂ = ⟪valueCLM Ω B u, valueCLM Ω B v⟫_ℂ + ⟪magGradCLM Ω B u, magGradCLM Ω B v⟫_ℂ := by
  unfold valueCLM magGradCLM
  exact WithLp.prod_inner_apply u.val v.val

/-- Graph squared-norm identity `‖u‖² = ‖valueCLM u‖² + ‖magGradCLM u‖²` on `FormDomain Ω B`. -/
theorem norm_sq_formDomain {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) :
    ‖u‖ ^ 2 = ‖valueCLM Ω B u‖ ^ 2 + ‖magGradCLM Ω B u‖ ^ 2 := by
  unfold valueCLM magGradCLM
  exact WithLp.prod_norm_sq_eq_of_L2 u.val

theorem norm_valueCLM_le_norm {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) : ‖valueCLM Ω B u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_formDomain u, sq_nonneg ‖magGradCLM Ω B u‖,
    norm_nonneg (valueCLM Ω B u), norm_nonneg u]

theorem norm_magGradCLM_le_norm {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) : ‖magGradCLM Ω B u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_formDomain u, sq_nonneg ‖valueCLM Ω B u‖,
    norm_nonneg (magGradCLM Ω B u), norm_nonneg u]

/-- Sequential density of smooth test functions in `FormDomain Ω B`. -/
theorem exists_seq_ofTestFun_tendsto {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) :
    ∃ (φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : ∀ k, IsTestFunOn Ω (φ k)),
      Tendsto (fun k ↦ ofTestFun B (φ k) (hφ k)) atTop (𝓝 u) := by
  obtain ⟨J, hJ_mem, hJ_tend⟩ :=
    mem_closure_iff_seq_limit.mp
      (u.property : u.val ∈ closure (SetLike.coe (testJetSubmodule Ω B)))
  have hJ_ex : ∀ k, ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ),
      J k = WithLp.toLp 2 ((hφ.memLp 2).toLp φ, (hφ.memLp_magGrad B 2).toLp (magGrad B φ)) := by
    intro k; exact hJ_mem k
  choose φ hJ_ex' using hJ_ex
  choose hφ hJeq using hJ_ex'
  refine ⟨φ, hφ, ?_⟩
  rw [tendsto_subtype_rng]
  exact hJ_tend.congr fun k ↦ hJeq k

/-- Continuous sesquilinear magnetic Dirichlet energy form on `FormDomain Ω B`. -/
def sesqEnergyForm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    FormDomain Ω B →L⋆[ℂ] FormDomain Ω B →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ (FormDomain Ω B) _ ℂ).flip (magGradCLM Ω B)).comp
    ((innerSL ℂ).comp (magGradCLM Ω B))

/-- Sesquilinear magnetic Dirichlet energy form `⟪(-i ∇ + A_B) u, (-i ∇ + A_B) v⟫_{L²(Ω)}`. -/
def energyForm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) (u v : FormDomain Ω B) : ℂ :=
  ⟪magGradCLM Ω B u, magGradCLM Ω B v⟫_ℂ

/-- Quadratic magnetic Dirichlet energy `‖(-i ∇ + A_B) u‖²_{L²(Ω)}`. -/
def energy (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) (u : FormDomain Ω B) : ℝ :=
  ‖magGradCLM Ω B u‖ ^ 2

@[simp, grind =]
theorem sesqEnergyForm_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u v : FormDomain Ω B) : sesqEnergyForm Ω B u v = energyForm Ω B u v := by
  unfold sesqEnergyForm energyForm; rfl

theorem energyForm_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) (u v : FormDomain Ω B) :
    energyForm Ω B u v = ⟪magGradCLM Ω B u, magGradCLM Ω B v⟫_ℂ := by unfold energyForm; rfl

theorem energy_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) (u : FormDomain Ω B) :
    energy Ω B u = ‖magGradCLM Ω B u‖ ^ 2 := by unfold energy; rfl

theorem energyForm_conj_symm {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u v : FormDomain Ω B) : starRingEnd ℂ (energyForm Ω B u v) = energyForm Ω B v u :=
  inner_conj_symm _ _

@[simp, grind =]
theorem energyForm_self_eq_energy {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) : energyForm Ω B u u = (energy Ω B u : ℂ) := by
  unfold energyForm energy; simp [inner_self_eq_norm_sq_to_K]

theorem energy_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ} (u : FormDomain Ω B) :
    0 ≤ energy Ω B u := sq_nonneg _

theorem shifted_norm_sq_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) :
    (sesqEnergyForm Ω B u u).re + ‖valueCLM Ω B u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [sesqEnergyForm_apply, energyForm_self_eq_energy, Complex.ofReal_re, energy_def,
    norm_sq_formDomain, add_comm]

/-- Evaluation of `energy` on a smooth test function `φ`. -/
theorem energy_ofTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ) :
    energy Ω B (ofTestFun B φ hφ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖magGrad B φ x‖ ^ 2 := by
  have h := congrArg Complex.re (energyForm_self_eq_energy (ofTestFun B φ hφ))
  rw [Complex.ofReal_re, energyForm_def, magGradCLM_ofTestFun, inner_toLp_eq_setIntegral] at h
  have hpt : (fun x ↦ ⟪magGrad B φ x, magGrad B φ x⟫_ℂ) =
      fun x ↦ ((‖magGrad B φ x‖ ^ 2 : ℝ) : ℂ) :=
    funext fun x ↦ by simp [inner_self_eq_norm_sq_to_K]
  rw [hpt, integral_complex_ofReal, Complex.ofReal_re] at h
  exact h.symm

/-- Distributional integration by parts for elements of `FormDomain Ω B` against test functions. -/
theorem inner_magGradCLM_single_testFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (u : FormDomain Ω B) (j : Fin 2) {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : IsTestFunOn Ω g) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪g x, (magGradCLM Ω B u x) j⟫_ℂ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪magGrad B g x j, valueCLM Ω B u x⟫_ℂ := by
  let Gvec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun x ↦ g x • EuclideanSpace.single j (1 : ℂ)
  have hGvec_cd : ContDiff ℝ ∞ Gvec := hg.1.smul contDiff_const
  have hGvec_cs : HasCompactSupport Gvec :=
    HasCompactSupport.of_support_subset_isCompact hg.2.1 fun x hx ↦
      subset_tsupport g (mem_support.mpr fun h0 ↦ mem_support.mp hx (by simp [Gvec, h0]))
  have hGvec_mem : MemLp Gvec 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hGvec_cd.continuous.memLp_of_hasCompactSupport hGvec_cs).mono_measure Measure.restrict_le_self
  have hg_mg := hg.magGrad_coord B j
  have hLHS : ∀ w : FormDomain Ω B,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪g x, (magGradCLM Ω B w x) j⟫_ℂ =
        ⟪hGvec_mem.toLp Gvec, magGradCLM Ω B w⟫_ℂ := fun w ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (hGvec_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; fin_cases j <;> simp [Gvec, PiLp.inner_apply, Fin.sum_univ_two]
  have hRHS : ∀ w : FormDomain Ω B,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪magGrad B g x j, valueCLM Ω B w x⟫_ℂ =
        ⟪(hg_mg.memLp 2).toLp (fun x ↦ magGrad B g x j), valueCLM Ω B w⟫_ℂ := fun w ↦ by
    rw [L2.inner_def]
    exact integral_congr_ae ((hg_mg.memLp 2).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hLHS u, hRHS u]
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  have hstep : ∀ k : ℕ,
      ⟪hGvec_mem.toLp Gvec, magGradCLM Ω B (ofTestFun B (φ k) (hφ k))⟫_ℂ =
        ⟪(hg_mg.memLp 2).toLp (fun x ↦ magGrad B g x j),
          valueCLM Ω B (ofTestFun B (φ k) (hφ k))⟫_ℂ := fun k ↦ by
    rw [magGradCLM_ofTestFun, valueCLM_ofTestFun, inner_toLp_eq_setIntegral,
      inner_toLp_eq_setIntegral]
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪Gvec x, magGrad B (φ k) x⟫_ℂ =
        ∫ x : EuclideanSpace ℝ (Fin 2), ⟪g x, magGrad B (φ k) x j⟫_ℂ := by
      have hcongr : ∀ x, ⟪Gvec x, magGrad B (φ k) x⟫_ℂ = ⟪g x, magGrad B (φ k) x j⟫_ℂ := fun x ↦ by
        fin_cases j <;> simp [Gvec, PiLp.inner_apply, Fin.sum_univ_two]
      simp_rw [hcongr]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hg.eq_zero_of_notMem hx, inner_zero_left]
    have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ⟪magGrad B g x j, φ k x⟫_ℂ =
        ∫ x : EuclideanSpace ℝ (Fin 2), ⟪magGrad B g x j, φ k x⟫_ℂ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hg_mg.eq_zero_of_notMem hx, inner_zero_left]
    rw [h1, h2, ← integral_inner_magGrad_coord_eq B j hg.1 (hφ k).1 (hφ k).2.1]
  exact tendsto_nhds_unique
    ((((innerSL ℂ (hGvec_mem.toLp Gvec)).comp (magGradCLM Ω B)).continuous.tendsto u).comp hlim)
    (((((innerSL ℂ ((hg_mg.memLp 2).toLp _)).comp (valueCLM Ω B)).continuous.tendsto u).comp
      hlim).congr fun k ↦ (hstep k).symm)

/-- Closability of the magnetic gradient: `valueCLM Ω B` is injective. -/
theorem valueCLM_injective (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    Function.Injective (valueCLM Ω B) := by
  intro u v huv
  suffices h0 : u - v = 0 from sub_eq_zero.mp h0
  set w := u - v
  have hw : valueCLM Ω B w = 0 := by simp [w, map_sub, huv]
  have hGcoord : ∀ j : Fin 2,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), magGradCLM Ω B w x j = 0 := by
    intro j
    have hloc : LocallyIntegrableOn (fun x ↦ magGradCLM Ω B w x j)
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume :=
      (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).locallyIntegrableOn_comp
        (Lp.locallyIntegrableOn (magGradCLM Ω B w) (by simp))
    have hae0 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs ↦ by
      let gC : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (g x : ℂ)
      have hgC : IsTestFunOn Ω gC := ⟨Complex.ofRealCLM.contDiff.comp hg,
        hgc.comp_left Complex.ofReal_zero, by simpa [gC, tsupport, Function.support] using hgs⟩
      have hpt : (fun x ↦ g x • magGradCLM Ω B w x j) =
          fun x ↦ ⟪gC x, magGradCLM Ω B w x j⟫_ℂ :=
        funext fun x ↦ by simp [gC, RCLike.inner_apply, Complex.real_smul, mul_comm]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _)) fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)],
        hpt, inner_magGradCLM_single_testFun w j hgC, hw]
      refine integral_eq_zero_of_ae ((Lp.coeFn_zero ℂ 2 _).mono fun x hx ↦ ?_)
      change ⟪magGrad B gC x j, (0 : Lp ℂ 2 _) x⟫_ℂ = 0
      rw [hx]; simp
    exact (ae_restrict_iff' Ω.isOpen.measurableSet).mpr hae0
  have hG : magGradCLM Ω B w = 0 := by
    apply Lp.ext
    have hae_vec : (magGradCLM Ω B w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      refine ((hGcoord 0).and (hGcoord 1)).mono fun x ⟨h0, h1⟩ ↦ ?_
      ext j; fin_cases j
      · simpa using h0
      · simpa using h1
    exact hae_vec.trans
      (Lp.coeFn_zero (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).symm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_sq_formDomain, hw, hG]; simp))

/-- Dense range of `valueCLM Ω B` in `L²(Ω; ℂ)`. -/
theorem denseRange_valueCLM (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    DenseRange (valueCLM Ω B) := by
  refine (dense_coreDomain Ω).mono ?_
  rintro f ⟨φ, hφ, rfl⟩
  exact ⟨ofTestFun B φ hφ, valueCLM_ofTestFun B φ hφ⟩

end MagneticDirichlet
