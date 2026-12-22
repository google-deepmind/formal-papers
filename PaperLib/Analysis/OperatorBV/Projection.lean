/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Nullspace
public import PaperLib.Analysis.OperatorBV.REllipticity
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Orthogonal Nullspace Projections for $\mathbb{C}$-Elliptic First-Order Operators

For finite-dimensional real inner product spaces `E`, `V`, `W`, a $\mathbb{C}$-elliptic symbol
`A : E →L[ℝ] (V →L[ℝ] W)`, and a finite Borel measure `ν` on `E` supported on a closed ball such
that restriction to `L²(ν; V)` is injective on `aNullPolySpace A`, this module constructs the
canonical linear nullspace projection `nullspaceProjectionL : Lp V p ν →ₗ[ℝ] aNullPolySpace A`
and its bounded `L^p` realizations `nullspaceProjectionCLM` and `nullspaceProjectionToLpCLM`
for every `1 ≤ p ≤ ∞` (via an `L²(ν)`-orthonormal basis of the finite-dimensional polynomial
nullspace), establishes idempotence on `aNullPolySpace A`, coincidence with the orthogonal
projection at `p = 2`, and injectivity of restriction for sets of positive Lebesgue measure and
nonempty bounded Lipschitz hypersurfaces.

## Main declarations

* `OperatorBV.aNullPolySpace.memLp_of_ae_mem_closedBall`,
  `OperatorBV.aNullPolySpace.toLpL`.
* `OperatorBV.nullspaceProjectionL`, `OperatorBV.nullspaceProjectionL_apply`,
  `OperatorBV.nullspaceProjectionL_self`,
  `OperatorBV.nullspaceProjectionCLM`,
  `OperatorBV.toLpL_nullspaceProjectionL_two_eq_orthogonalProjection`,
  `OperatorBV.nullspaceProjectionToLpCLM`.
* `OperatorBV.injective_aNullPolySpace_toLpL_of_volume_pos`,
  `OperatorBV.injective_aNullPolySpace_toLpL_of_isLipschitzHypersurface`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace OperatorBV

section ProjectionDef

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ W] in
/-- Every polynomial nullspace element `P : aNullPolySpace A` lies in `MemLp _ p ν` for every
finite Borel measure `ν` supported a.e. inside a closed ball. -/
theorem aNullPolySpace.memLp_of_ae_mem_closedBall {A : E →L[ℝ] (V →L[ℝ] W)}
    {ν : Measure E} [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (p : ℝ≥0∞) (P : aNullPolySpace A) : MemLp (P : E → V) p ν := by
  rcases hsupp with ⟨R, hR⟩
  have hcont : Continuous (P : E → V) := (contDiff_of_mem_aNullPolySpace P.property).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable (max C 0) ?_
  filter_upwards [hR] with x hx
  exact (hC x hx).trans (le_max_left C 0)

omit [FiniteDimensional ℝ W] in
/-- Canonical linear embedding of `aNullPolySpace A` into `Lp V p ν` for a finite Borel measure `ν`
supported a.e. inside a closed ball. -/
def aNullPolySpace.toLpL (A : E →L[ℝ] (V →L[ℝ] W)) (ν : Measure E) [IsFiniteMeasure ν]
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) (p : ℝ≥0∞) :
    aNullPolySpace A →ₗ[ℝ] Lp V p ν where
  toFun P := MemLp.toLp (P : E → V) (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p P)
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [
      MemLp.coeFn_toLp (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p (P + Q)),
      Lp.coeFn_add
        (MemLp.toLp (P : E → V) (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p P))
        (MemLp.toLp (Q : E → V) (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p Q)),
      MemLp.coeFn_toLp (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p P),
      MemLp.coeFn_toLp (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p Q)]
      with x h1 h2 h3 h4
    have h1' : ((MemLp.toLp ((P + Q : aNullPolySpace A) : E → V)
        (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p (P + Q))) : E → V) x =
        (P : E → V) x + (Q : E → V) x := h1
    exact h1'.trans ((congrArg₂ (· + ·) h3.symm h4.symm).trans h2.symm)
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [
      MemLp.coeFn_toLp (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p (c • P)),
      Lp.coeFn_smul c
        (MemLp.toLp (P : E → V) (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p P)),
      MemLp.coeFn_toLp (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p P)]
      with x h1 h2 h3
    have h1' : ((MemLp.toLp ((c • P : aNullPolySpace A) : E → V)
        (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p (c • P))) : E → V) x =
        c • (P : E → V) x := h1
    exact h1'.trans ((congrArg (c • ·) h3.symm).trans h2.symm)

omit [FiniteDimensional ℝ W] in
theorem aNullPolySpace.coeFn_toLpL {A : E →L[ℝ] (V →L[ℝ] W)} {ν : Measure E} [IsFiniteMeasure ν]
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) (p : ℝ≥0∞)
    (P : aNullPolySpace A) : (aNullPolySpace.toLpL A ν hsupp p P : E → V) =ᵐ[ν] P :=
  MemLp.coeFn_toLp (aNullPolySpace.memLp_of_ae_mem_closedBall hsupp p P)

/-- The finite-dimensional `L²(ν; V)` image of `aNullPolySpace A`. -/
def nullspaceL2Range {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) :
    Submodule ℝ (Lp V 2 ν) :=
  let _ := hA
  LinearMap.range (aNullPolySpace.toLpL A ν hsupp 2)

instance instFiniteDimensionalNullspaceL2Range {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsCEllipticSymbol A) (ν : Measure E) [IsFiniteMeasure ν]
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) :
    FiniteDimensional ℝ (nullspaceL2Range hA ν hsupp) := by
  let _ : FiniteDimensional ℝ (aNullPolySpace A) := hA.finiteDimensional_aNullPolySpace
  exact LinearMap.finiteDimensional_range (aNullPolySpace.toLpL A ν hsupp 2)

/-- The `j`-th polynomial nullspace basis element corresponding to `stdOrthonormalBasis ℝ` on
`nullspaceL2Range hA ν hsupp`. -/
def nullspaceOrthoPoly {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (j : Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp))) : aNullPolySpace A :=
  let S := nullspaceL2Range hA ν hsupp
  let b := stdOrthonormalBasis ℝ S
  let e : aNullPolySpace A ≃ₗ[ℝ] S :=
    LinearEquiv.ofInjective (aNullPolySpace.toLpL A ν hsupp 2) hinj
  e.symm (b j)

private lemma toLpL_nullspaceOrthoPoly {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (j : Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp))) :
    aNullPolySpace.toLpL A ν hsupp 2 (nullspaceOrthoPoly hA ν hsupp hinj j) =
      (stdOrthonormalBasis ℝ (nullspaceL2Range hA ν hsupp) j : Lp V 2 ν) := by
  dsimp only [nullspaceOrthoPoly]
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (aNullPolySpace.toLpL A ν hsupp 2) hinj).apply_symm_apply _)

omit [FiniteDimensional ℝ W] in
private lemma inner_toLpL_eq_integral {A : E →L[ℝ] (V →L[ℝ] W)} {ν : Measure E} [IsFiniteMeasure ν]
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp V p ν) (P : aNullPolySpace A) :
    Integrable (fun x ↦ ⟪(u : E → V) x, (P : E → V) x⟫_ℝ) ν := by
  rcases hsupp with ⟨R, hR⟩
  have hcont : Continuous (P : E → V) := (contDiff_of_mem_aNullPolySpace P.property).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hcont.continuousOn
  set M := max C 0
  have hmem1 : MemLp (u : E → V) 1 ν := (Lp.memLp u).mono_exponent (Fact.out : 1 ≤ p)
  refine Integrable.mono' ((memLp_one_iff_integrable.mp hmem1).norm.const_mul M)
    (continuous_inner.comp_aestronglyMeasurable₂ (Lp.aestronglyMeasurable u)
      hcont.aestronglyMeasurable) ?_
  filter_upwards [hR] with x hx
  rw [Real.norm_eq_abs, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _))

/-- **Canonical `L^p(ν) →ₗ[ℝ] aNullPolySpace A` nullspace projection** (`1 ≤ p ≤ ∞`) induced by an
`L²(ν)`-orthonormal basis of `aNullPolySpace A`. -/
def nullspaceProjectionL {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp V p ν →ₗ[ℝ] aNullPolySpace A :=
  let n := Module.finrank ℝ (nullspaceL2Range hA ν hsupp)
  let f := nullspaceOrthoPoly hA ν hsupp hinj
  { toFun := fun u ↦ ∑ j : Fin n, (∫ x, ⟪(u : E → V) x, (f j : E → V) x⟫_ℝ ∂ν) • f j
    map_add' := fun u v ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, ← integral_add (inner_toLpL_eq_integral hsupp u (f j))
        (inner_toLpL_eq_integral hsupp v (f j))]
      refine congrArg (· • f j) (integral_congr_ae ?_)
      filter_upwards [Lp.coeFn_add u v] with x hx
      have hx' : ((u + v : Lp V p ν) : E → V) x = (u : E → V) x + (v : E → V) x := hx
      rw [hx', inner_add_left]
    map_smul' := fun c u ↦ by
      simp only [RingHom.id_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← smul_eq_mul, ← integral_smul]
      refine congrArg (· • f j) (integral_congr_ae ?_)
      filter_upwards [Lp.coeFn_smul c u] with x hx
      have hx' : ((c • u : Lp V p ν) : E → V) x = c • (u : E → V) x := hx
      rw [hx', real_inner_smul_left, smul_eq_mul] }

theorem nullspaceProjectionL_apply {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp V p ν) :
    nullspaceProjectionL hA ν hsupp hinj p u =
      ∑ j : Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp)),
        (∫ x, ⟪(u : E → V) x, (nullspaceOrthoPoly hA ν hsupp hinj j : E → V) x⟫_ℝ ∂ν) •
          nullspaceOrthoPoly hA ν hsupp hinj j := by
  simp [nullspaceProjectionL]

/-- `nullspaceProjectionL` fixes every polynomial nullspace element `P : aNullPolySpace A`. -/
theorem nullspaceProjectionL_self {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (P : aNullPolySpace A) :
    nullspaceProjectionL hA ν hsupp hinj p (aNullPolySpace.toLpL A ν hsupp p P) = P := by
  let S := nullspaceL2Range hA ν hsupp
  let b := stdOrthonormalBasis ℝ S
  let e : aNullPolySpace A ≃ₗ[ℝ] S :=
    LinearEquiv.ofInjective (aNullPolySpace.toLpL A ν hsupp 2) hinj
  apply hinj
  rw [nullspaceProjectionL_apply, map_sum]
  have hterm (j : Fin (Module.finrank ℝ S)) :
      aNullPolySpace.toLpL A ν hsupp 2
          ((∫ x, ⟪(aNullPolySpace.toLpL A ν hsupp p P : E → V) x,
              (nullspaceOrthoPoly hA ν hsupp hinj j : E → V) x⟫_ℝ ∂ν) •
            nullspaceOrthoPoly hA ν hsupp hinj j) =
        (⟪b j, e P⟫_ℝ • b j : S) := by
    rw [map_smul, toLpL_nullspaceOrthoPoly]
    congr 1
    rw [Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [aNullPolySpace.coeFn_toLpL hsupp p P,
      aNullPolySpace.coeFn_toLpL hsupp 2 P,
      aNullPolySpace.coeFn_toLpL hsupp 2 (nullspaceOrthoPoly hA ν hsupp hinj j)] with x h1 h2 h3
    rw [toLpL_nullspaceOrthoPoly] at h3
    rw [h1, h3, real_inner_comm]
    exact congrArg (⟪(nullspaceOrthoPoly hA ν hsupp hinj j : E → V) x, ·⟫_ℝ) h2.symm
  simp_rw [hterm, ← Submodule.coe_sum, ← b.repr_apply_apply]
  rw [b.sum_repr (e P)]
  rfl

/-- At `p = 2`, `nullspaceProjectionL` agrees with the `L²(ν)` orthogonal projection onto the
nullspace subspace. -/
theorem toLpL_nullspaceProjectionL_two_eq_orthogonalProjection {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsCEllipticSymbol A) (ν : Measure E) [IsFiniteMeasure ν]
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2)) (u : Lp V 2 ν) :
    have : CompleteSpace (nullspaceL2Range hA ν hsupp) := FiniteDimensional.completeSpace ℝ _
    aNullPolySpace.toLpL A ν hsupp 2 (nullspaceProjectionL hA ν hsupp hinj 2 u) =
      ((nullspaceL2Range hA ν hsupp).orthogonalProjectionOnto u : Lp V 2 ν) := by
  have : CompleteSpace (nullspaceL2Range hA ν hsupp) := FiniteDimensional.completeSpace ℝ _
  let S := nullspaceL2Range hA ν hsupp
  let b := stdOrthonormalBasis ℝ S
  change aNullPolySpace.toLpL A ν hsupp 2 (nullspaceProjectionL hA ν hsupp hinj 2 u) =
    (S.orthogonalProjectionOnto u : Lp V 2 ν)
  rw [nullspaceProjectionL_apply, map_sum, b.orthogonalProjectionOnto_apply_eq_sum u,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, toLpL_nullspaceOrthoPoly, Submodule.coe_smul]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [aNullPolySpace.coeFn_toLpL hsupp 2 (nullspaceOrthoPoly hA ν hsupp hinj j)]
    with x hx
  rw [toLpL_nullspaceOrthoPoly] at hx
  rw [hx, real_inner_comm]

/-- Bounded linear nullspace projection `Lp V p ν →L[ℝ] Lp V p ν'`. -/
def nullspaceProjectionCLM {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {ν ν' : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (hsupp' : ∃ R : ℝ, ∀ᵐ x ∂ν', x ∈ Metric.closedBall 0 R)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp V p ν →L[ℝ] Lp V p ν' :=
  let n := Module.finrank ℝ (nullspaceL2Range hA ν hsupp)
  let f := nullspaceOrthoPoly hA ν hsupp hinj
  let Tlin : Lp V p ν →ₗ[ℝ] Lp V p ν' :=
    (aNullPolySpace.toLpL A ν' hsupp' p).comp (nullspaceProjectionL hA ν hsupp hinj p)
  LinearMap.mkContinuousOfExistsBound Tlin <| by
    rcases hsupp with ⟨R, hR⟩
    have hbd_j : ∀ j : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂ν, ‖(f j : E → V) x‖ ≤ M := fun j ↦ by
      have hcont : Continuous (f j : E → V) :=
          (contDiff_of_mem_aNullPolySpace (f j).property).continuous
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨max C 0, le_max_right C 0, ?_⟩
      filter_upwards [hR] with x hx; exact (hC x hx).trans (le_max_left C 0)
    choose M hM0 hM using hbd_j
    let K : ℝ :=
      (∑ j : Fin n, M j * ‖aNullPolySpace.toLpL A ν' hsupp' p (f j)‖) *
        (ν Set.univ).toReal ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
    refine ⟨K, fun u ↦ ?_⟩
    have hT_eq : Tlin u = ∑ j : Fin n,
        (∫ x, ⟪(u : E → V) x, (f j : E → V) x⟫_ℝ ∂ν) •
          aNullPolySpace.toLpL A ν' hsupp' p (f j) := by
      dsimp only [Tlin, LinearMap.comp_apply]
      rw [nullspaceProjectionL_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    have hu1 : (eLpNorm (u : E → V) 1 ν).toReal ≤
        ‖u‖ * (ν Set.univ).toReal ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
        (Lp.aestronglyMeasurable u)
      have hfin : eLpNorm (u : E → V) p ν *
          ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (ENNReal.rpow_ne_top_of_nonneg (by
          rcases eq_top_or_lt_top p with rfl | hpt
          · norm_num
          · have hp1 : (1 : ℝ) ≤ p.toReal :=
              (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt.ne).mpr Fact.out
            have hinv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
            simp only [ENNReal.toReal_one, div_one]; linarith) (measure_ne_top ν Set.univ))
      have htr := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow] at htr
    have hmem1 : MemLp (u : E → V) 1 ν := (Lp.memLp u).mono_exponent (Fact.out : 1 ≤ p)
    rw [hT_eq]
    calc ‖∑ j : Fin n, (∫ x, ⟪(u : E → V) x, (f j : E → V) x⟫_ℝ ∂ν) •
            aNullPolySpace.toLpL A ν' hsupp' p (f j)‖
        ≤ ∑ j : Fin n, ‖(∫ x, ⟪(u : E → V) x, (f j : E → V) x⟫_ℝ ∂ν) •
            aNullPolySpace.toLpL A ν' hsupp' p (f j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, |∫ x, ⟪(u : E → V) x, (f j : E → V) x⟫_ℝ ∂ν| *
            ‖aNullPolySpace.toLpL A ν' hsupp' p (f j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, (M j * (eLpNorm (u : E → V) 1 ν).toReal) *
            ‖aNullPolySpace.toLpL A ν' hsupp' p (f j)‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hint_le : |∫ x, ⟪(u : E → V) x, (f j : E → V) x⟫_ℝ ∂ν| ≤
              ∫ x, M j * ‖(u : E → V) x‖ ∂ν := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le
              ((memLp_one_iff_integrable.mp hmem1).norm.const_mul (M j)) ?_
            filter_upwards [hM j] with x hx
            rw [Real.norm_eq_abs, mul_comm]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
          refine hint_le.trans ?_
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hM0 j)
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
            ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
      _ = (∑ j : Fin n, M j * ‖aNullPolySpace.toLpL A ν' hsupp' p (f j)‖) *
            (eLpNorm (u : E → V) 1 ν).toReal := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ K * ‖u‖ := by
          dsimp only [K]
          calc (∑ j : Fin n, M j * ‖aNullPolySpace.toLpL A ν' hsupp' p (f j)‖) *
                  (eLpNorm (u : E → V) 1 ν).toReal
              ≤ (∑ j : Fin n, M j * ‖aNullPolySpace.toLpL A ν' hsupp' p (f j)‖) *
                  (‖u‖ * (ν Set.univ).toReal ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) :=
                mul_le_mul_of_nonneg_left hu1
                  (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM0 j) (norm_nonneg _))
            _ = _ := by ring

@[simp] theorem nullspaceProjectionCLM_apply {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {ν ν' : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (hsupp' : ∃ R : ℝ, ∀ᵐ x ∂ν', x ∈ Metric.closedBall 0 R)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp V p ν) :
    nullspaceProjectionCLM hA hsupp hinj hsupp' p u =
      aNullPolySpace.toLpL A ν' hsupp' p (nullspaceProjectionL hA ν hsupp hinj p u) := by
  simp [nullspaceProjectionCLM, nullspaceProjectionL_apply]

/-- Bounded linear nullspace projection from `Lp V p ν` into `Lp V p (volume.restrict Ω)` for any
bounded open set `Ω ⊆ E`. -/
def nullspaceProjectionToLpCLM {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {ν : Measure E} [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp V p ν →L[ℝ] Lp V p (volume.restrict (Ω : Set E)) :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by
    simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top⟩
  have hΩsupp : ∃ R : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hR hx⟩
  nullspaceProjectionCLM hA hsupp hinj hΩsupp p

/-! ### Section 2: Injectivity Criteria for Polynomial Nullspace Restrictions -/

omit [FiniteDimensional ℝ W] in
/-- Restriction to `L²(volume.restrict S; V)` is injective on `aNullPolySpace A` whenever `S` is a
bounded measurable set of strictly positive Lebesgue measure. -/
theorem injective_aNullPolySpace_toLpL_of_volume_pos {A : E →L[ℝ] (V →L[ℝ] W)}
    {S : Set E} (_hSm : MeasurableSet S) (hSb : Bornology.IsBounded S) (hSpos : 0 < volume S)
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂volume.restrict S, x ∈ Metric.closedBall 0 R) :
    let _ : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hSb.measure_lt_top⟩
    Function.Injective (aNullPolySpace.toLpL A (volume.restrict S) hsupp 2) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hSb.measure_lt_top⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro P hP
  rw [LinearMap.mem_ker] at hP
  have hae : (P : E → V) =ᵐ[volume.restrict S] 0 :=
    (aNullPolySpace.coeFn_toLpL hsupp 2 P).symm.trans (hP ▸ Lp.coeFn_zero V 2 (volume.restrict S))
  obtain ⟨l, hPl⟩ := ((mem_aNullPolySpace_iff A (P : E → V)).mp P.property).1
  ext x
  exact congrFun (polyMap_eq_zero_of_ae_zero_of_isAddHaarMeasure hPl hSpos.ne' hae) x

/-- Restriction to `L²(μHE[d - 1].restrict Γ; V)` is injective on `aNullPolySpace A` whenever `A`
is $\mathbb{C}$-elliptic and `Γ` is a nonempty bounded Lipschitz hypersurface. -/
theorem injective_aNullPolySpace_toLpL_of_isLipschitzHypersurface {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ,
      x ∈ Metric.closedBall 0 R) :
    let _ : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
      hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
    Function.Injective
      (aNullPolySpace.toLpL A ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ)
        hsupp 2) := by
  have : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
    hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro P hP
  rw [LinearMap.mem_ker] at hP
  have hae : (P : EuclideanSpace ℝ (Fin d) → V) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] 0 :=
    (aNullPolySpace.coeFn_toLpL hsupp 2 P).symm.trans (hP ▸ Lp.coeFn_zero V 2 _)
  ext x
  exact congrFun
    (PaperLib.OperatorBV.IsCEllipticSymbol.eq_zero_of_ae_eq_zero_isLipschitzHypersurface
      hA hΓ hΓne P.property hae) x

end ProjectionDef
end OperatorBV
