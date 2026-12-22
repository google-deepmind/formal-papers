/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Scalar Mixed-Dirichlet Poincaré Inequalities, Boundary-Mean Coercivity, and Trace Quotients

Under standard Lean axioms, scalar mixed-boundary variational foundations on bounded Lipschitz
domains
$\Omega \subseteq \mathbb{R}^d$ ($0 < d$), extending `TauCeti.PDE.partialBoundaryTraceL` and
`ContinuousLinearMap.zeroTraceForm` from `BoundaryTrace` and `DirichletNeumann`:

1. **Scalar Mixed-Dirichlet Subspace $H^1(\Omega, \Gamma)$ & Dirichlet Energy Form**:
   defines `scalarMixedDirichletSubmodule hd hΩ Γ := (partialBoundaryTraceL hd hΩ Γ).ker`,
   proves closedness, completeness, and $W^{1,2}_0(\Omega) \le H^1(\Omega, \Gamma)$, and introduces
   the symmetric continuous bilinear Dirichlet energy form `TauCeti.PDE.dirichletEnergyForm`.
2. **Scalar Mixed-Dirichlet Poincaré Inequality**: deduces compactness of
   `W1p.value : W^{1,2}(\Omega) \to L^2(\Omega)` from
   `isCompactOperator_wkpCastLEL_of_isBoundedLipschitzDomain` and applies Peetre's compact-error
   estimate (`ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate`) on connected bounded
   Lipschitz domains with $\sigma_\partial(\Gamma) > 0$ to prove
   `TauCeti.PDE.exists_poincare_scalarMixedDirichlet` and coercivity of
   `zeroTraceForm (dirichletEnergyForm Ω) (partialBoundaryTraceL hd hΩ Γ)`.
3. **Finite Surface Measure, Boundary-Mean Functional & Augmented Poincaré Coercivity**:
   proves `IsFiniteMeasure (euclideanSurfaceMeasure Ω)`, defines `TauCeti.PDE.boundaryIntegralL` and
   `TauCeti.PDE.boundaryMeanL`, verifies `boundaryMeanL (constW1p hfin c) = c` when
   $\sigma_\partial(\Gamma) > 0$, and proves global coercivity of
   `TauCeti.PDE.meanAugmentedEnergyForm` under standard Lean axioms.
4. **Canonical Quotient Trace Spaces $H^{1/2}(\partial\Omega)$, $H^{1/2}(\Gamma)$,
   $H^{1/2}_{00}(S)$**: defines Banach quotient spaces `TauCeti.PDE.BoundaryTraceSpace` and
   `TauCeti.PDE.PartialTraceSpace` together with surjective quotient trace maps
   `boundaryTraceQuotL`, `partialTraceQuotL`, restriction `boundaryToPartialQuotL`, zero-extension
   kernel disjointness `disjoint_ker_boundaryToPartialQuotL` (modeling $H^{1/2}_{00}(S) \cap
   H^{1/2}_{00}(B) = \{0\}$), boundary-mean descent `boundaryMeanQuotL`, and zero-trace
   coercivity so `IsCoercive.harmonicLift` and `IsCoercive.dirichletToNeumann` apply directly.
5. **Non-vacuity Witnesses & Sharpness Counterexamples**: instantiates mixed-trace and
   mean-augmented coercivity on the 2D unit ball using `const_one_not_mem_w1p0Submodule_ball`,
   and refutes coercivity of `dirichletEnergyForm` globally and of the empty-Dirichlet ($\Gamma =
   \emptyset$) specializations.

## Main declarations

* `TauCeti.PDE.scalarMixedDirichletSubmodule`, `TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff`,
  `TauCeti.PDE.isClosed_scalarMixedDirichletSubmodule`,
  `TauCeti.PDE.completeSpace_scalarMixedDirichletSubmodule`,
  `TauCeti.PDE.w1p0Submodule_le_scalarMixedDirichletSubmodule`, `TauCeti.PDE.dirichletEnergyForm`,
  `TauCeti.PDE.dirichletEnergyForm_apply`, `TauCeti.PDE.dirichletEnergyForm_symm`,
  `TauCeti.PDE.dirichletEnergyForm_self`, `TauCeti.PDE.opNorm_dirichletEnergyForm_le`.
* `TauCeti.PDE.isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.exists_poincare_scalarMixedDirichlet`,
  `TauCeti.PDE.isCoercive_zeroTraceForm_partialBoundaryTrace`.
* `TauCeti.PDE.isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.boundaryIntegralL`, `TauCeti.PDE.boundaryMeanL`,
  `TauCeti.PDE.boundaryMeanL_constW1p`, `TauCeti.PDE.meanAugmentedEnergyForm`,
  `TauCeti.PDE.isCoercive_meanAugmentedEnergyForm`.
* `TauCeti.PDE.BoundaryTraceSpace`, `TauCeti.PDE.boundaryTraceQuotL`,
  `TauCeti.PDE.PartialTraceSpace`, `TauCeti.PDE.partialTraceQuotL`,
  `TauCeti.PDE.boundaryToPartialQuotL`, `TauCeti.PDE.isCoercive_zeroTraceForm_partialTraceQuot`,
  `TauCeti.PDE.isCoercive_zeroTraceForm_boundaryTraceQuot`,
  `TauCeti.PDE.disjoint_ker_boundaryToPartialQuotL`, `TauCeti.PDE.boundaryMeanQuotL`.
* `TauCeti.PDE.isCoercive_zeroTraceForm_partialTraceQuot_unitBall`,
  `TauCeti.PDE.isCoercive_meanAugmentedEnergyForm_unitBall`,
  `TauCeti.PDE.not_isCoercive_dirichletEnergyForm_of_nonempty`,
  `TauCeti.PDE.not_isCoercive_meanAugmentedEnergyForm_empty_unitBall`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Section 1: Scalar Mixed-Dirichlet Subspace and Dirichlet Energy Form -/

section MixedDirichletAndEnergy

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (Γ : Set (EuclideanSpace ℝ (Fin d)))

/-- The scalar mixed-Dirichlet Sobolev subspace `H¹(Ω, Γ) := ker (partialBoundaryTraceL hd hΩ Γ)`
of functions in `W^{1,2}(Ω)` whose boundary trace vanishes `σ_∂`-a.e. on `Γ`. -/
def scalarMixedDirichletSubmodule : Submodule ℝ (W1p volume Ω 2) :=
  (partialBoundaryTraceL hd hΩ Γ).ker

/-- Definitional unfolding of `scalarMixedDirichletSubmodule`. -/
theorem scalarMixedDirichletSubmodule_def :
    scalarMixedDirichletSubmodule hd hΩ Γ = (partialBoundaryTraceL hd hΩ Γ).ker := rfl

/-- Membership characterization for `scalarMixedDirichletSubmodule`. -/
@[simp, grind =]
theorem mem_scalarMixedDirichletSubmodule_iff (u : W1p volume Ω 2) :
    u ∈ scalarMixedDirichletSubmodule hd hΩ Γ ↔ partialBoundaryTraceL hd hΩ Γ u = 0 := Iff.rfl

/-- `scalarMixedDirichletSubmodule hd hΩ Γ` is norm-closed in `W^{1,2}(Ω)`. -/
instance isClosed_scalarMixedDirichletSubmodule :
    IsClosed (scalarMixedDirichletSubmodule hd hΩ Γ : Set (W1p volume Ω 2)) :=
  (partialBoundaryTraceL hd hΩ Γ).isClosed_ker

/-- `scalarMixedDirichletSubmodule hd hΩ Γ` is a complete real Hilbert space. -/
instance completeSpace_scalarMixedDirichletSubmodule :
    CompleteSpace (scalarMixedDirichletSubmodule hd hΩ Γ) :=
  (isClosed_scalarMixedDirichletSubmodule hd hΩ Γ).completeSpace_coe

/-- Every zero-boundary function `u ∈ W^{1,2}_0(Ω)` lies in `H¹(Ω, Γ)` for any `Γ`. -/
theorem w1p0Submodule_le_scalarMixedDirichletSubmodule :
    (w1p0Submodule volume Ω 2).toSubmodule ≤ scalarMixedDirichletSubmodule hd hΩ Γ := by
  intro u hu
  rw [ClosedSubmodule.mem_toSubmodule_iff,
    mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ] at hu
  rw [mem_scalarMixedDirichletSubmodule_iff]
  exact norm_le_zero_iff.mp <| by
    simpa [hu] using norm_partialBoundaryTraceL_le hd hΩ Γ u

/-- Pure-Neumann specialization (`Γ = ∅`): `H¹(Ω, ∅) = ⊤`. -/
theorem scalarMixedDirichletSubmodule_empty :
    scalarMixedDirichletSubmodule hd hΩ ∅ = ⊤ := by
  ext u
  simp only [mem_scalarMixedDirichletSubmodule_iff, Submodule.mem_top, iff_true]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr ?_)
  exact le_antisymm
    ((measure_mono (subset_univ _)).trans_eq (by rw [Measure.restrict_apply_univ, measure_empty]))
    zero_le

omit hd hΩ Γ in
/-- The continuous symmetric bilinear Dirichlet energy form
`a(u, v) = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ` on `W^{1,2}(Ω)`. -/
def dirichletEnergyForm (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp W1p.gradient W1p.gradient

omit hd hΩ Γ in
/-- Definitional unfolding of `dirichletEnergyForm`. -/
theorem dirichletEnergyForm_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    dirichletEnergyForm Ω = (innerSL ℝ).bilinearComp W1p.gradient W1p.gradient := rfl

omit hd hΩ Γ in
/-- Pointwise evaluation of `dirichletEnergyForm`. -/
@[simp, grind =]
theorem dirichletEnergyForm_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u v : W1p volume Ω 2) :
    dirichletEnergyForm Ω u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [dirichletEnergyForm_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

omit hd hΩ Γ in
/-- Symmetry of `dirichletEnergyForm`. -/
theorem dirichletEnergyForm_symm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u v : W1p volume Ω 2) :
    dirichletEnergyForm Ω u v = dirichletEnergyForm Ω v u := by
  rw [dirichletEnergyForm_apply, dirichletEnergyForm_apply, real_inner_comm]

omit hd hΩ Γ in
/-- Diagonal evaluation `dirichletEnergyForm Ω u u = ‖W1p.gradient u‖ ^ 2`. -/
theorem dirichletEnergyForm_self (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    dirichletEnergyForm Ω u u = ‖W1p.gradient u‖ ^ 2 := by
  rw [dirichletEnergyForm_apply, real_inner_self_eq_norm_sq]

omit hd hΩ Γ in
/-- Operator-norm bound `‖dirichletEnergyForm Ω‖ ≤ 1`. -/
theorem opNorm_dirichletEnergyForm_le (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ‖dirichletEnergyForm Ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg u)) fun v ↦ ?_
  rw [one_mul, dirichletEnergyForm_apply, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans <|
    mul_le_mul (W1p.norm_gradient_le u) (W1p.norm_gradient_le v) (norm_nonneg _) (norm_nonneg _)

end MixedDirichletAndEnergy

/-! ### Section 2: Scalar Mixed-Dirichlet Poincaré Inequality -/

section MixedPoincare

/-- **Scalar Rellich--Kondrachov compactness**: on any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`),
the canonical embedding `W1p.value : W^{1,2}(Ω) →L[ℝ] L²(Ω)` is compact. -/
theorem isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
  have heq : (W1p.value (mu := volume) (Omega := Ω) (p := 2) :
        W1p volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      wkpCastLEL (Ω := Ω) (Nat.zero_le 1) := by
    funext u
    rw [← Wkp.value_one (u := u),
      ← value_wkpCastLEL (Ω := Ω) (Nat.zero_le 1) u, Wkp.value_zero]
  rw [heq]
  exact isCompactOperator_wkpCastLEL_of_isBoundedLipschitzDomain hd hΩ zero_lt_one

private theorem disjoint_ker_gradientL_scalarMixedDirichletSubmodule {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    Disjoint (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).ker
      (scalarMixedDirichletSubmodule hd hΩ Γ) := by
  rw [Submodule.disjoint_def]
  intro u hu_grad hu_dir
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu_grad
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hu_grad
  have htr : frontierTraceEuclidL hd hΩ u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ continuousOn_const hc
  have hpart : partialBoundaryTraceL hd hΩ Γ u = 0 :=
    (mem_scalarMixedDirichletSubmodule_iff hd hΩ Γ u).mp hu_dir
  have hzero : (partialBoundaryTraceL hd hΩ Γ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ] 0 := by
    rw [hpart]
    exact Lp.coeFn_zero ℝ 2 _
  have hne :
      (ae ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ)).NeBot :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hΓ.ne')
  have hc_ae : ∀ᵐ _x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ,
      c = 0 := by
    filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ Γ u, ae_restrict_of_ae htr, hzero]
      with x hx1 hx2 hx3
    rw [← hx2, ← hx1, hx3, Pi.zero_apply]
  have hc0 : c = 0 := hc_ae.exists.choose_spec
  refine W1p.ext_value ?_
  rw [map_zero]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hc] with x hx
  rw [hx, hc0]
  rfl

/-- **Scalar Mixed-Dirichlet Poincaré Inequality (under standard Lean axioms)**: on any connected
(or preconnected)
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) and boundary set `Γ` with `0 < σ_∂(Γ)`, there exists
`C > 0` such that `C * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2` for every
`u ∈ scalarMixedDirichletSubmodule hd hΩ Γ`. -/
theorem exists_poincare_scalarMixedDirichlet {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ scalarMixedDirichletSubmodule hd hΩ Γ,
      C * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
  have hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  have hbound : ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ 1 * ‖W1p.gradient (mu := volume) (Omega := Ω) (p := 2) u‖ +
        ‖W1p.value (mu := volume) (Omega := Ω) (p := 2) u‖ := fun u ↦ by
    rw [one_mul, add_comm]
    exact W1p.norm_le_norm_value_add_norm_gradient u
  obtain ⟨c, hc, hlin⟩ := ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)) hK hbound
    (isClosed_scalarMixedDirichletSubmodule hd hΩ Γ)
    (disjoint_ker_gradientL_scalarMixedDirichletSubmodule hd hΩ hconn hΓ)
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun u hu ↦ ?_⟩
  have h1 : c * ‖u‖ ≤ ‖W1p.gradient u‖ := hlin u hu
  have h2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg u)) h1 2
  rwa [mul_pow] at h2

private theorem isCoercive_zeroTraceForm_of_forall {E T : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup T] [NormedSpace ℝ T]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T} {C : ℝ} (hC : 0 < C)
    (h : ∀ u ∈ γ.ker, C * ‖u‖ ^ 2 ≤ a u u) :
    IsCoercive (ContinuousLinearMap.zeroTraceForm a γ) := by
  refine ⟨C, hC, fun u₀ ↦ ?_⟩
  rw [ContinuousLinearMap.zeroTraceForm_apply, ← Submodule.norm_coe u₀, mul_assoc, ← sq]
  exact h u₀ u₀.property

/-- Coercivity of `zeroTraceForm (dirichletEnergyForm Ω) (partialBoundaryTraceL hd hΩ Γ)` on
preconnected bounded Lipschitz domains when `0 < euclideanSurfaceMeasure Ω Γ`. -/
theorem isCoercive_zeroTraceForm_partialBoundaryTrace {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    IsCoercive (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω)
      (partialBoundaryTraceL hd hΩ Γ)) := by
  obtain ⟨C, hC, hpoinc⟩ := exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓ
  refine isCoercive_zeroTraceForm_of_forall hC fun u hu ↦ ?_
  rw [dirichletEnergyForm_self]
  exact hpoinc u hu

end MixedPoincare

/-! ### Section 3: Finite Surface Measure, Boundary Mean, and Augmented Energy Coercivity -/

section BoundaryMeanAndAugmentedCoercivity

/-- On any bounded Lipschitz domain `Ω ⊆ ℝ^d`, the Euclidean frontier surface measure is finite. -/
theorem isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (euclideanSurfaceMeasure Ω) :=
  ⟨by
    rw [euclideanSurfaceMeasure_univ, ← inter_self (frontier Ω),
      ← euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet]
    exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (Γ : Set (EuclideanSpace ℝ (Fin d)))

/-- Continuous linear boundary integral functional on `W^{1,2}(Ω)`, integrating
`partialBoundaryTraceL hd hΩ Γ u` over `Γ` with respect to `euclideanSurfaceMeasure Ω`. -/
def boundaryIntegralL : W1p volume Ω 2 →L[ℝ] ℝ :=
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  (Set.setIntegralLp (𝕜 := ℝ) Set.univ
    (measure_lt_top ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ)
      Set.univ)).comp
    (partialBoundaryTraceL hd hΩ Γ)

/-- Definitional unfolding of `boundaryIntegralL`. -/
theorem boundaryIntegralL_def :
    boundaryIntegralL hd hΩ Γ =
      (Set.setIntegralLp (𝕜 := ℝ) Set.univ
        (have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
        measure_lt_top ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ)
          Set.univ)).comp
        (partialBoundaryTraceL hd hΩ Γ) := rfl

/-- Pointwise evaluation of `boundaryIntegralL`. -/
@[simp, grind =]
theorem boundaryIntegralL_apply (u : W1p volume Ω 2) :
    boundaryIntegralL hd hΩ Γ u =
      ∫ x, (partialBoundaryTraceL hd hΩ Γ u : EuclideanSpace ℝ (Fin d) → ℝ) x
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) := by
  rw [boundaryIntegralL, ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply,
    Measure.restrict_univ]

/-- Evaluating `boundaryIntegralL` on `constW1p hfin c` gives `σ_∂(Γ) * c`. -/
theorem boundaryIntegralL_constW1p (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (c : ℝ) :
    boundaryIntegralL hd hΩ Γ (constW1p hfin c) =
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ).toReal * c := by
  rw [boundaryIntegralL_apply]
  have hae : (partialBoundaryTraceL hd hΩ Γ (constW1p hfin c) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ] fun _ ↦ c :=
    (partialBoundaryTraceL_ae_eq hd hΩ Γ (constW1p hfin c)).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae hd hΩ hfin c))
  rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    smul_eq_mul]

/-- Continuous linear boundary mean functional
`u ↦ σ_∂(Γ)⁻¹ * ∫_Γ (γ_Γ u) dσ_∂` on `W^{1,2}(Ω)` (equal to the true average when `0 < σ_∂(Γ)`). -/
def boundaryMeanL : W1p volume Ω 2 →L[ℝ] ℝ :=
  ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ).toReal)⁻¹ •
    boundaryIntegralL hd hΩ Γ

/-- Definitional unfolding of `boundaryMeanL`. -/
theorem boundaryMeanL_def :
    boundaryMeanL hd hΩ Γ =
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ).toReal)⁻¹ •
        boundaryIntegralL hd hΩ Γ := rfl

/-- Pointwise evaluation of `boundaryMeanL`. -/
theorem boundaryMeanL_apply (u : W1p volume Ω 2) :
    boundaryMeanL hd hΩ Γ u =
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ).toReal)⁻¹ *
        ∫ x, (partialBoundaryTraceL hd hΩ Γ u : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) := by
  rw [boundaryMeanL, smul_apply, smul_eq_mul, boundaryIntegralL_apply]

/-- On `Γ` of positive surface measure, `boundaryMeanL` preserves constant functions `constW1p`. -/
theorem boundaryMeanL_constW1p
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    boundaryMeanL hd hΩ Γ (constW1p hfin c) = c := by
  have hsurf : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hpos : 0 < (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ).toReal :=
    ENNReal.toReal_pos hΓ.ne' (measure_lt_top _ Γ).ne
  rw [boundaryMeanL, smul_apply, smul_eq_mul,
    boundaryIntegralL_constW1p hd hΩ Γ hfin c, inv_mul_cancel_left₀ hpos.ne']

/-- The boundary-mean augmented Dirichlet energy form
`a_Γ(u, v) = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + boundaryMeanL u * boundaryMeanL v` on
`W^{1,2}(Ω)`. -/
def meanAugmentedEnergyForm : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  dirichletEnergyForm Ω + (boundaryMeanL hd hΩ Γ).smulRight (boundaryMeanL hd hΩ Γ)

/-- Definitional unfolding of `meanAugmentedEnergyForm`. -/
theorem meanAugmentedEnergyForm_def :
    meanAugmentedEnergyForm hd hΩ Γ =
      dirichletEnergyForm Ω + (boundaryMeanL hd hΩ Γ).smulRight (boundaryMeanL hd hΩ Γ) := rfl

/-- Pointwise evaluation of `meanAugmentedEnergyForm`. -/
@[simp, grind =]
theorem meanAugmentedEnergyForm_apply (u v : W1p volume Ω 2) :
    meanAugmentedEnergyForm hd hΩ Γ u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        boundaryMeanL hd hΩ Γ u * boundaryMeanL hd hΩ Γ v := by
  rw [meanAugmentedEnergyForm_def, add_apply, add_apply, dirichletEnergyForm_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

/-- Symmetry of `meanAugmentedEnergyForm`. -/
theorem meanAugmentedEnergyForm_symm (u v : W1p volume Ω 2) :
    meanAugmentedEnergyForm hd hΩ Γ u v = meanAugmentedEnergyForm hd hΩ Γ v u := by
  rw [meanAugmentedEnergyForm_apply, meanAugmentedEnergyForm_apply,
    real_inner_comm (W1p.gradient v), mul_comm (boundaryMeanL hd hΩ Γ v)]

/-- Diagonal evaluation `meanAugmentedEnergyForm hd hΩ Γ u u = ‖∇u‖² + (mean u)²`. -/
theorem meanAugmentedEnergyForm_self (u : W1p volume Ω 2) :
    meanAugmentedEnergyForm hd hΩ Γ u u =
      ‖W1p.gradient u‖ ^ 2 + (boundaryMeanL hd hΩ Γ u) ^ 2 := by
  rw [meanAugmentedEnergyForm_apply, real_inner_self_eq_norm_sq, ← sq]

/-- **Boundary-Mean Augmented Poincaré Coercivity (under standard Lean axioms)**: on any
preconnected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) and boundary set `Γ` with `0 < σ_∂(Γ)`,
`meanAugmentedEnergyForm hd hΩ Γ` is globally coercive on `W^{1,2}(Ω)`. -/
theorem isCoercive_meanAugmentedEnergyForm
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    IsCoercive (meanAugmentedEnergyForm hd hΩ Γ) := by
  let T : W1p volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × ℝ :=
    (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).prod (boundaryMeanL hd hΩ Γ)
  have hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  have hbound : ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ 1 * ‖T u‖ + ‖W1p.value (mu := volume) (Omega := Ω) (p := 2) u‖ := fun u ↦ by
    have hle : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply, Prod.norm_def] using
        le_max_left ‖W1p.gradient u‖ ‖boundaryMeanL hd hΩ Γ u‖
    rw [one_mul, add_comm]
    exact (W1p.norm_le_norm_value_add_norm_gradient u).trans (by gcongr)
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume Ω 2)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    have hgrad : W1p.gradient u = 0 := by
      have h1 := congrArg Prod.fst (LinearMap.mem_ker.mp hu)
      simpa only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
        Prod.fst_zero] using h1
    have hmean : boundaryMeanL hd hΩ Γ u = 0 := by
      have h2 := congrArg Prod.snd (LinearMap.mem_ker.mp hu)
      simpa only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
        Prod.snd_zero] using h2
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
    have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
    have hu_eq : u = constW1p hfin c := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [hc, value_constW1p_ae hfin c] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hc0 : c = 0 := by
      rw [← boundaryMeanL_constW1p hd hΩ Γ hΓ hfin c, ← hu_eq, hmean]
    rw [hu_eq, hc0]
    refine W1p.ext_value (Lp.ext ?_)
    have hval0 : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero _
    filter_upwards [value_constW1p_ae hfin 0,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2
    rw [hx1, hval0]
    exact hx2.symm
  obtain ⟨c, hc, hlin⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hbound isClosed_univ hdisj
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun u ↦ ?_⟩
  have h1 : c * ‖u‖ ≤ ‖T u‖ := hlin u Submodule.mem_top
  have h2 : (c * ‖u‖) ^ 2 ≤ ‖T u‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg u)) h1 2
  have hmax : ‖T u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + (boundaryMeanL hd hΩ Γ u) ^ 2 := by
    rw [Prod.norm_def]
    simp only [T, ContinuousLinearMap.prod_apply, Real.norm_eq_abs]
    rcases le_total ‖W1p.gradient u‖ |boundaryMeanL hd hΩ Γ u| with hle | hle
    · rw [max_eq_right hle, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg ‖W1p.gradient u‖)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (sq_nonneg (boundaryMeanL hd hΩ Γ u))
  have hfinal := h2.trans hmax
  rw [mul_pow] at hfinal
  simpa only [meanAugmentedEnergyForm_self, mul_assoc, ← sq] using hfinal

end BoundaryMeanAndAugmentedCoercivity

/-! ### Section 4: Canonical Quotient Trace Spaces `H^{1/2}(∂Ω)`, `H^{1/2}(Γ)`, `H^{1/2}_{00}(S)` -/

section QuotientTraceSpaces

/-- Closedness instance for `(w1p0Submodule volume Ω 2).toSubmodule` so that
`BoundaryTraceSpace Ω` automatically inherits `NormedAddCommGroup` and `CompleteSpace`. -/
instance isClosed_w1p0Submodule_toSubmodule {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed ((w1p0Submodule volume Ω 2).toSubmodule : Set (W1p volume Ω 2)) :=
  (w1p0Submodule volume Ω 2).isClosed

/-- Canonical full-boundary trace Banach quotient space
`H^{1/2}(∂Ω) := W^{1,2}(Ω) ⧸ W^{1,2}_0(Ω)`. -/
abbrev BoundaryTraceSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  (W1p volume Ω 2) ⧸ (w1p0Submodule volume Ω 2).toSubmodule

/-- Surjective canonical quotient trace operator `W^{1,2}(Ω) →L[ℝ] H^{1/2}(∂Ω)` with kernel
`W^{1,2}_0(Ω)`. -/
def boundaryTraceQuotL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ] BoundaryTraceSpace Ω := (w1p0Submodule volume Ω 2).toSubmodule.mkQL

/-- Definitional unfolding of `boundaryTraceQuotL`. -/
theorem boundaryTraceQuotL_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    boundaryTraceQuotL Ω = (w1p0Submodule volume Ω 2).toSubmodule.mkQL := rfl

/-- Pointwise evaluation of `boundaryTraceQuotL`. -/
theorem boundaryTraceQuotL_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) : boundaryTraceQuotL Ω u = Submodule.Quotient.mk u := rfl

/-- `boundaryTraceQuotL Ω` is surjective onto `BoundaryTraceSpace Ω`. -/
theorem boundaryTraceQuotL_surjective {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Function.Surjective (boundaryTraceQuotL Ω) :=
  (w1p0Submodule volume Ω 2).toSubmodule.mkQ_surjective

/-- The kernel of `boundaryTraceQuotL Ω` is `(w1p0Submodule volume Ω 2).toSubmodule`. -/
theorem ker_boundaryTraceQuotL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (boundaryTraceQuotL Ω).ker = (w1p0Submodule volume Ω 2).toSubmodule := Submodule.ker_mkQ _

/-- Zero characterization for `boundaryTraceQuotL Ω u`. -/
@[simp, grind =]
theorem boundaryTraceQuotL_eq_zero_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) : boundaryTraceQuotL Ω u = 0 ↔ u ∈ w1p0Submodule volume Ω 2 :=
  Submodule.Quotient.mk_eq_zero _

/-- Canonical partial-boundary trace Banach quotient space
`H^{1/2}(Γ) := W^{1,2}(Ω) ⧸ H¹(Ω, Γ)`. -/
abbrev PartialTraceSpace {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :=
  (W1p volume Ω 2) ⧸ (scalarMixedDirichletSubmodule hd hΩ Γ)

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (Γ : Set (EuclideanSpace ℝ (Fin d)))

/-- Surjective canonical partial-boundary quotient trace operator
`W^{1,2}(Ω) →L[ℝ] PartialTraceSpace hd hΩ Γ` with kernel `scalarMixedDirichletSubmodule hd hΩ Γ`. -/
def partialTraceQuotL : W1p volume Ω 2 →L[ℝ] PartialTraceSpace hd hΩ Γ :=
  (scalarMixedDirichletSubmodule hd hΩ Γ).mkQL

/-- Definitional unfolding of `partialTraceQuotL`. -/
theorem partialTraceQuotL_def :
    partialTraceQuotL hd hΩ Γ = (scalarMixedDirichletSubmodule hd hΩ Γ).mkQL := rfl

/-- Pointwise evaluation of `partialTraceQuotL`. -/
theorem partialTraceQuotL_apply (u : W1p volume Ω 2) :
    partialTraceQuotL hd hΩ Γ u = Submodule.Quotient.mk u := rfl

/-- `partialTraceQuotL hd hΩ Γ` is surjective onto `PartialTraceSpace hd hΩ Γ`. -/
theorem partialTraceQuotL_surjective : Function.Surjective (partialTraceQuotL hd hΩ Γ) :=
  (scalarMixedDirichletSubmodule hd hΩ Γ).mkQ_surjective

/-- The kernel of `partialTraceQuotL hd hΩ Γ` is `scalarMixedDirichletSubmodule hd hΩ Γ`. -/
theorem ker_partialTraceQuotL :
    (partialTraceQuotL hd hΩ Γ).ker = scalarMixedDirichletSubmodule hd hΩ Γ := Submodule.ker_mkQ _

/-- Zero characterization for `partialTraceQuotL hd hΩ Γ u`. -/
@[simp, grind =]
theorem partialTraceQuotL_eq_zero_iff (u : W1p volume Ω 2) :
    partialTraceQuotL hd hΩ Γ u = 0 ↔ partialBoundaryTraceL hd hΩ Γ u = 0 :=
  Submodule.Quotient.mk_eq_zero _

/-- Canonical continuous linear restriction `H^{1/2}(∂Ω) →L[ℝ] H^{1/2}(Γ)`, factoring
`partialTraceQuotL hd hΩ Γ` through `boundaryTraceQuotL Ω`. Its kernel when `Γ = ∂Ω \ S` is the
Lions--Magenes zero-extension trace space `H^{1/2}_{00}(S)`. -/
def boundaryToPartialQuotL : BoundaryTraceSpace Ω →L[ℝ] PartialTraceSpace hd hΩ Γ :=
  (w1p0Submodule volume Ω 2).toSubmodule.liftQL (partialTraceQuotL hd hΩ Γ)
    ((ker_partialTraceQuotL hd hΩ Γ).symm ▸ w1p0Submodule_le_scalarMixedDirichletSubmodule hd hΩ Γ)

/-- Definitional unfolding of `boundaryToPartialQuotL`. -/
theorem boundaryToPartialQuotL_def :
    boundaryToPartialQuotL hd hΩ Γ =
      (w1p0Submodule volume Ω 2).toSubmodule.liftQL (partialTraceQuotL hd hΩ Γ)
        ((ker_partialTraceQuotL hd hΩ Γ).symm ▸
          w1p0Submodule_le_scalarMixedDirichletSubmodule hd hΩ Γ) := rfl

/-- Factorization `(boundaryToPartialQuotL hd hΩ Γ).comp (boundaryTraceQuotL Ω) =
partialTraceQuotL hd hΩ Γ`. -/
theorem boundaryToPartialQuotL_comp_boundaryTraceQuotL :
    (boundaryToPartialQuotL hd hΩ Γ).comp (boundaryTraceQuotL Ω) = partialTraceQuotL hd hΩ Γ := by
  ext u; rfl

/-- Pointwise evaluation of `boundaryToPartialQuotL` on `boundaryTraceQuotL Ω u`. -/
@[simp, grind =]
theorem boundaryToPartialQuotL_apply (u : W1p volume Ω 2) :
    boundaryToPartialQuotL hd hΩ Γ (boundaryTraceQuotL Ω u) = partialTraceQuotL hd hΩ Γ u := rfl

/-- `boundaryToPartialQuotL hd hΩ Γ` is surjective onto `PartialTraceSpace hd hΩ Γ`. -/
theorem boundaryToPartialQuotL_surjective :
    Function.Surjective (boundaryToPartialQuotL hd hΩ Γ) := fun q ↦ by
  obtain ⟨u, rfl⟩ := partialTraceQuotL_surjective hd hΩ Γ q
  exact ⟨boundaryTraceQuotL Ω u, rfl⟩

/-- Zero-trace coercivity of `dirichletEnergyForm Ω` with respect to `partialTraceQuotL hd hΩ Γ`,
enabling direct application of `IsCoercive.harmonicLift` and `IsCoercive.dirichletToNeumann`. -/
theorem isCoercive_zeroTraceForm_partialTraceQuot
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    IsCoercive
      (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω) (partialTraceQuotL hd hΩ Γ)) := by
  obtain ⟨C, hC, hpoinc⟩ := exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓ
  refine isCoercive_zeroTraceForm_of_forall hC fun u hu ↦ ?_
  rw [dirichletEnergyForm_self]
  exact hpoinc u (by rwa [← ker_partialTraceQuotL hd hΩ Γ])

private theorem exists_poincare_w1p0 {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ w1p0Submodule volume Ω 2,
      C * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ n =>
    obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
    let R : ℝ := max R₀ 1
    have hsub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
    refine ⟨((2 * R) ^ 2 + 1)⁻¹, by positivity, fun u hu ↦ ?_⟩
    have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub hu
    have hsq_val : ‖W1p.value u‖ ^ 2 ≤ (2 * R) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
      nlinarith [norm_nonneg (W1p.value u), norm_nonneg (W1p.gradient u)]
    have hnorm_sq : ‖u‖ ^ 2 ≤ ((2 * R) ^ 2 + 1) * ‖W1p.gradient u‖ ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith

omit hd hΩ Γ in
/-- Zero-trace coercivity of `dirichletEnergyForm Ω` with respect to `boundaryTraceQuotL Ω` on
any bounded open domain `Ω ⊆ ℝ^d` (`0 < d`), enabling direct application of
`IsCoercive.harmonicLift` and `IsCoercive.dirichletToNeumann` on `BoundaryTraceSpace Ω`. -/
theorem isCoercive_zeroTraceForm_boundaryTraceQuot (hd : 0 < d)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCoercive
      (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω) (boundaryTraceQuotL Ω)) := by
  obtain ⟨C, hC, hpoinc⟩ := exists_poincare_w1p0 hd hΩ_bdd
  refine isCoercive_zeroTraceForm_of_forall hC fun u hu ↦ ?_
  rw [dirichletEnergyForm_self]
  exact hpoinc u ((boundaryTraceQuotL_eq_zero_iff Ω u).mp (LinearMap.mem_ker.mp hu))

/-- **Zero-extension trace disjointness (`H^{1/2}_{00}(S) ∩ H^{1/2}_{00}(B) = {0}`)**: if
`σ_∂(∂Ω \ (S ∪ B)) = 0`, then a boundary trace in `BoundaryTraceSpace Ω` vanishing on both `S` and
`B` is zero. -/
theorem disjoint_ker_boundaryToPartialQuotL {S B : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ (S ∪ B)) = 0) :
    Disjoint (boundaryToPartialQuotL hd hΩ S).ker (boundaryToPartialQuotL hd hΩ B).ker := by
  rw [Submodule.disjoint_def]
  intro φ hφS hφB
  obtain ⟨u, rfl⟩ := boundaryTraceQuotL_surjective Ω φ
  have hS0 : partialBoundaryTraceL hd hΩ S u = 0 := by
    rw [← partialTraceQuotL_eq_zero_iff hd hΩ S u, ← boundaryToPartialQuotL_apply hd hΩ S u]
    exact LinearMap.mem_ker.mp hφS
  have hB0 : partialBoundaryTraceL hd hΩ B u = 0 := by
    rw [← partialTraceQuotL_eq_zero_iff hd hΩ B u, ← boundaryToPartialQuotL_apply hd hΩ B u]
    exact LinearMap.mem_ker.mp hφB
  let σ : Measure (EuclideanSpace ℝ (Fin d)) :=
    euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let Z : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x ≠ 0}
  have hZ : MeasurableSet Z :=
    (Lp.stronglyMeasurable (frontierTraceEuclidL hd hΩ u)).measurable
      isClosed_singleton.isOpen_compl.measurableSet
  have hZ_on (T : Set (EuclideanSpace ℝ (Fin d))) (hT0 : partialBoundaryTraceL hd hΩ T u = 0) :
      σ (Z ∩ T) = 0 := by
    have hae : frontierTraceEuclidL hd hΩ u =ᵐ[σ.restrict T] 0 :=
      (partialBoundaryTraceL_ae_eq hd hΩ T u).symm.trans (hT0 ▸ Lp.coeFn_zero ℝ 2 _)
    have h0 : (σ.restrict T) Z = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply hZ] at h0
  have hsub : Z ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (Z ∩ S) ∪ (Z ∩ B) ∪ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ (S ∪ B)) := by
    rintro x ⟨hxZ, hxF⟩
    by_cases hxS : x ∈ S
    · exact Or.inl (Or.inl ⟨hxZ, hxS⟩)
    · by_cases hxB : x ∈ B
      · exact Or.inl (Or.inr ⟨hxZ, hxB⟩)
      · exact Or.inr ⟨hxF, fun hU ↦ hU.elim hxS hxB⟩
  have hZF : σ (Z ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) = 0 :=
    le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (by rw [measure_union_null (hZ_on S hS0) (hZ_on B hB0), zero_add, hcover])))
      zero_le
  have hZ0 : σ Z = 0 := by
    simpa only [σ, euclideanSurfaceMeasure_apply _ hZ,
      euclideanSurfaceMeasure_apply _ (hZ.inter isClosed_frontier.measurableSet),
      inter_assoc, inter_self] using hZF
  have hu_tr0 : frontierTraceEuclidL hd hΩ u = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr hZ0)
  exact (boundaryTraceQuotL_eq_zero_iff Ω u).mpr
    ((mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ u).mpr hu_tr0)

/-- The kernel of `boundaryMeanL hd hΩ Γ` contains `scalarMixedDirichletSubmodule hd hΩ Γ`. -/
theorem scalarMixedDirichletSubmodule_le_ker_boundaryMeanL :
    scalarMixedDirichletSubmodule hd hΩ Γ ≤ (boundaryMeanL hd hΩ Γ).ker := by
  intro u hu
  rw [mem_scalarMixedDirichletSubmodule_iff] at hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, boundaryMeanL_apply]
  have hzero : (partialBoundaryTraceL hd hΩ Γ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ] fun _ ↦ 0 :=
    hu ▸ Lp.coeFn_zero ℝ 2 _
  rw [integral_congr_ae hzero, integral_zero, mul_zero]

/-- Quotient-descended continuous linear boundary mean functional
`PartialTraceSpace hd hΩ Γ →L[ℝ] ℝ` factoring `boundaryMeanL hd hΩ Γ`. -/
def boundaryMeanQuotL : PartialTraceSpace hd hΩ Γ →L[ℝ] ℝ :=
  (scalarMixedDirichletSubmodule hd hΩ Γ).liftQL (boundaryMeanL hd hΩ Γ)
    (scalarMixedDirichletSubmodule_le_ker_boundaryMeanL hd hΩ Γ)

/-- Definitional unfolding of `boundaryMeanQuotL`. -/
theorem boundaryMeanQuotL_def :
    boundaryMeanQuotL hd hΩ Γ =
      (scalarMixedDirichletSubmodule hd hΩ Γ).liftQL (boundaryMeanL hd hΩ Γ)
        (scalarMixedDirichletSubmodule_le_ker_boundaryMeanL hd hΩ Γ) := rfl

/-- Factorization `(boundaryMeanQuotL hd hΩ Γ).comp (partialTraceQuotL hd hΩ Γ) =
boundaryMeanL hd hΩ Γ`. -/
theorem boundaryMeanQuotL_comp_partialTraceQuotL :
    (boundaryMeanQuotL hd hΩ Γ).comp (partialTraceQuotL hd hΩ Γ) = boundaryMeanL hd hΩ Γ := by
  ext u; rfl

/-- Pointwise evaluation of `boundaryMeanQuotL` on `partialTraceQuotL hd hΩ Γ u`. -/
@[simp, grind =]
theorem boundaryMeanQuotL_apply (u : W1p volume Ω 2) :
    boundaryMeanQuotL hd hΩ Γ (partialTraceQuotL hd hΩ Γ u) = boundaryMeanL hd hΩ Γ u := rfl

end QuotientTraceSpaces

/-! ### Section 5: Non-Vacuity Witnesses and Sharpness Counterexamples -/

section Witnesses

private theorem surfaceMeasure_frontier_unitBall_pos :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro Ω
  have hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
      0).isBoundedLipschitzDomain
  have hnot : constW1p (Ω := Ω) measure_ball_lt_top 1 ∉ w1p0Submodule volume Ω 2 :=
    const_one_not_mem_w1p0Submodule_ball (d := 2) zero_lt_two one_pos
  have htr_ne : frontierTraceEuclidL zero_lt_two hLip
      (constW1p (Ω := Ω) measure_ball_lt_top 1) ≠ 0 :=
    mt (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero zero_lt_two hLip _).mpr hnot
  by_contra hle
  have hzero : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 0 :=
    le_antisymm (not_lt.mp hle) zero_le
  have huniv : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) univ = 0 := by
    have happ := @euclideanSurfaceMeasure_apply 2 (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) isClosed_frontier.measurableSet
    rw [inter_self, hzero] at happ
    exact (euclideanSurfaceMeasure_univ _).trans happ.symm
  exact htr_ne <| Lp.ext <| ae_iff.mpr <|
    le_antisymm ((measure_mono (subset_univ _)).trans_eq huniv) zero_le

/-- **Positive non-vacuity witness 1**: on the 2D unit ball `Ω = B(0, 1) ⊆ ℝ²` with `Γ = ∂Ω`,
`zeroTraceForm (dirichletEnergyForm Ω) (partialTraceQuotL ...)` is coercive and
`IsCoercive.harmonicLift` and `IsCoercive.dirichletToNeumann` apply directly. -/
theorem isCoercive_zeroTraceForm_partialTraceQuot_unitBall :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    ∃ ha₀ : IsCoercive (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω)
        (partialTraceQuotL zero_lt_two hLip (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))))),
      ∀ φ : PartialTraceSpace zero_lt_two hLip (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
        partialTraceQuotL zero_lt_two hLip (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
          (IsCoercive.harmonicLift ha₀
            (partialTraceQuotL_surjective zero_lt_two hLip _) φ) = φ := by
  intro Ω hLip
  have hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball 0 1).isPreconnected
  have ha₀ : IsCoercive (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω)
      (partialTraceQuotL zero_lt_two hLip (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :=
    isCoercive_zeroTraceForm_partialTraceQuot zero_lt_two hLip _ hconn
      surfaceMeasure_frontier_unitBall_pos
  exact ⟨ha₀, fun φ ↦ IsCoercive.trace_harmonicLift ha₀ (partialTraceQuotL_surjective _ _ _) φ⟩

/-- **Positive non-vacuity witness 2**: on the 2D unit ball `Ω = B(0, 1) ⊆ ℝ²` with `Γ = ∂Ω`,
`meanAugmentedEnergyForm` is globally coercive and admits unique Neumann solvability via
`IsCoercive.existsUnique_neumann`. -/
theorem isCoercive_meanAugmentedEnergyForm_unitBall :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    IsCoercive (meanAugmentedEnergyForm zero_lt_two hLip
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      ∀ (ℓ : StrongDual ℝ (W1p volume Ω 2))
        (g : StrongDual ℝ (PartialTraceSpace zero_lt_two hLip
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))))),
        ∃! u : W1p volume Ω 2, ∀ v : W1p volume Ω 2,
          meanAugmentedEnergyForm zero_lt_two hLip
            (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) u v =
            ℓ v + g (partialTraceQuotL zero_lt_two hLip
              (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) v) := by
  intro Ω hLip
  have hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball 0 1).isPreconnected
  have ha : IsCoercive (meanAugmentedEnergyForm zero_lt_two hLip
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
    isCoercive_meanAugmentedEnergyForm zero_lt_two hLip _ hconn
      surfaceMeasure_frontier_unitBall_pos
  exact ⟨ha, IsCoercive.existsUnique_neumann (partialTraceQuotL_surjective _ _ _) ha⟩

/-- **Sharpness counterexample 1**: on any nonempty bounded open domain `Ω ⊆ ℝ^d`, the
unconstrained `dirichletEnergyForm Ω` is NOT coercive on `W^{1,2}(Ω)` (vanishes on `constW1p 1`). -/
theorem not_isCoercive_dirichletEnergyForm_of_nonempty {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    ¬ IsCoercive (dirichletEnergyForm Ω) := by
  rintro ⟨c, hc, hle⟩
  have hu_norm : ‖constW1p hfin 1‖ ^ 2 =
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [norm_constW1p_sq, one_pow, one_mul]
  have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
  have hdiag : dirichletEnergyForm Ω (constW1p hfin 1) (constW1p hfin 1) = 0 := by
    rw [dirichletEnergyForm_self, gradient_constW1p, norm_zero, zero_pow two_ne_zero]
  have h0 : c * ‖constW1p hfin 1‖ * ‖constW1p hfin 1‖ ≤ 0 := hdiag ▸ hle (constW1p hfin 1)
  have hpos : 0 < c * ‖constW1p hfin 1‖ * ‖constW1p hfin 1‖ := by
    rw [mul_assoc, ← sq, hu_norm]
    exact mul_pos hc hvol_pos
  linarith

private theorem not_isCoercive_zeroTraceForm_of_mem_ker {E T : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup T] [NormedSpace ℝ T]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T} {u : E}
    (hu : u ∈ γ.ker) (hu_pos : 0 < ‖u‖) (ha0 : a u u ≤ 0) :
    ¬ IsCoercive (ContinuousLinearMap.zeroTraceForm a γ) := by
  rintro ⟨c, hc, hle⟩
  have h0 : c * ‖(⟨u, hu⟩ : γ.ker)‖ * ‖(⟨u, hu⟩ : γ.ker)‖ ≤ 0 := by
    simpa only [ContinuousLinearMap.zeroTraceForm_apply] using (hle ⟨u, hu⟩).trans ha0
  have hpos : 0 < c * ‖(⟨u, hu⟩ : γ.ker)‖ * ‖(⟨u, hu⟩ : γ.ker)‖ := by
    rw [← Submodule.norm_coe (⟨u, hu⟩ : γ.ker), mul_assoc, ← sq]
    positivity
  linarith

private theorem not_isCoercive_meanAugmentedEnergyForm_empty_of_nonempty {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ¬ IsCoercive (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω)
        (partialTraceQuotL hd hΩ ∅)) ∧
      ¬ IsCoercive (meanAugmentedEnergyForm hd hΩ ∅) := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
  have hu_norm : ‖constW1p hfin 1‖ ^ 2 = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [norm_constW1p_sq, one_pow, one_mul]
  have hmem : constW1p hfin 1 ∈ (partialTraceQuotL hd hΩ ∅).ker := by
    rw [ker_partialTraceQuotL, scalarMixedDirichletSubmodule_empty]
    exact Submodule.mem_top
  refine ⟨?_, ?_⟩
  · refine not_isCoercive_zeroTraceForm_of_mem_ker hmem ?_ ?_
    · refine (norm_nonneg _).lt_of_ne' fun h0 ↦ ?_
      rw [h0, zero_pow two_ne_zero] at hu_norm
      linarith
    · rw [dirichletEnergyForm_self, gradient_constW1p, norm_zero, zero_pow two_ne_zero]
  · rintro ⟨c, hc, hle⟩
    have hmean0 : boundaryMeanL hd hΩ ∅ (constW1p hfin 1) = 0 := by
      rw [boundaryMeanL_def, smul_apply, smul_eq_mul, measure_empty, ENNReal.toReal_zero, inv_zero,
        zero_mul]
    have hdiag : meanAugmentedEnergyForm hd hΩ ∅ (constW1p hfin 1) (constW1p hfin 1) = 0 := by
      rw [meanAugmentedEnergyForm_self, gradient_constW1p, norm_zero, hmean0]
      norm_num
    have hpos : 0 < c * ‖constW1p hfin 1‖ * ‖constW1p hfin 1‖ := by
      rw [mul_assoc, ← sq, hu_norm]
      exact mul_pos hc hvol_pos
    linarith [hle (constW1p hfin 1)]

/-- **Sharpness counterexample 2**: dropping `0 < σ_∂(Γ)` (`Γ = ∅`) destroys coercivity of both
`zeroTraceForm (dirichletEnergyForm Ω) (partialTraceQuotL ... ∅)` and
`meanAugmentedEnergyForm ... ∅` on the 2D unit ball. -/
theorem not_isCoercive_meanAugmentedEnergyForm_empty_unitBall :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    ¬ IsCoercive (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω)
        (partialTraceQuotL zero_lt_two hLip ∅)) ∧
      ¬ IsCoercive (meanAugmentedEnergyForm zero_lt_two hLip ∅) := by
  intro Ω hLip
  exact not_isCoercive_meanAugmentedEnergyForm_empty_of_nonempty zero_lt_two hLip
    ⟨0, mem_ball_self one_pos⟩

end Witnesses

end TauCeti.PDE
